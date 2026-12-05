module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vipul K. Sharma, S. Sivaranjani, "Safe
   Control Design through Risk-Tunable Control Barrier Functions", arXiv:2309.10251 (v1),
   https://arxiv.org/abs/2309.10251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10251.ScenarioDesign
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.MeasureTheory.Constructions.CaratheodoryJoint
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Calafiore–Campi Sample-Complexity Theorem

Self-contained proof under standard Lean axioms of the repaired Calafiore–Campi (2006)
sample-complexity guarantee for the convex scenario control design program `RCP^t_N`
(`Draft-Safe-RL-Scenario.tex:457–463`):

1. **Deterministic support-constraint bound**: `card_supportSet_le_finrank` bounds the number of
   active support constraints of any convex program in a finite-dimensional real vector space by
   `Module.finrank ℝ U_t` via `Convex.radon_partition`, followed by greedy compression and
   fixed-size padding to cardinality `m = Module.finrank ℝ U_t`.
2. **Analytic binomial tail bound**: `choose_mul_one_sub_pow_le_of_bound` proves
   `(Nat.choose N m : ℝ) * (1 - ε) ^ (N - m) ≤ β` whenever
   `sampleComplexityBoundRepaired ε β m ≤ N`.
3. **Borel measurability and product-measure conditioning**: using
   `MeasureTheory.measurable_of_continuous_left_of_measurable_denseSeq` (`CaratheodoryJoint`),
   compact metric separability of `U`, and
   `MeasureTheory.Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm`, every `m`-subset
   event `E_I` is measurable and has product measure at most `(1 - ε) ^ (N - m)`.
4. **Headline repaired guarantees**: `thm_num_sample_repaired`,
   `thm_num_sample_good_event_repaired`, `thm_num_sample_repaired_of_feasible`, and the
   `EuclideanSpace ℝ (Fin m)` specializations `thm_num_sample_repaired_euclidean` and
   `thm_num_sample_repaired_of_feasible_euclidean`.

## Source correspondence

Anchored to `Draft-Safe-RL-Scenario.tex`:
- Theorem III.6 (`\label{thm:num_sample}`, `Draft-Safe-RL-Scenario.tex:457–471`, repaired third term
  `\frac{2m}{\epsilon}\ln\frac{2}{\epsilon}` per `\cite[Theorem 1]{calafiore2006scenario}`):
  `thm_num_sample_repaired`, `thm_num_sample_good_event_repaired`,
  `thm_num_sample_repaired_of_feasible`, `thm_num_sample_repaired_euclidean`.
-/

public section

namespace Papers.arxiv_2309_10251

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Support-Constraint Cardinality Bound and Greedy Irreducible Compression -/

section SupportConstraints

/-- **Deterministic support-constraint cardinality bound**: for a convex objective `C` on a convex
domain `U` in a finite-dimensional real vector space `U_t`, with convex constraint sets `f i`
(`i : ι`) and optimal point `uStar ∈ U ∩ ⋂ i, f i`, any finite set `S : Finset ι` of support
constraints (each of whose removal strictly lowers the optimal objective value) has cardinality at
most `Module.finrank ℝ U_t`. -/
theorem card_supportSet_le_finrank {U_t ι : Type*}
    [AddCommGroup U_t] [Module ℝ U_t] [FiniteDimensional ℝ U_t]
    {U : Set U_t} (hU : Convex ℝ U) {C : U_t → ℝ} (hC : ConvexOn ℝ U C)
    {f : ι → Set U_t} (hf : ∀ i, Convex ℝ (f i))
    {uStar : U_t} (hu_mem : uStar ∈ U ∩ ⋂ i, f i)
    (hu_min : IsMinOn C (U ∩ ⋂ i, f i) uStar)
    {S : Finset ι}
    (hS : ∀ k ∈ S, ∃ v ∈ U ∩ ⋂ (i : ι) (_ : i ≠ k), f i, C v < C uStar) :
    S.card ≤ Module.finrank ℝ U_t := by
  classical
  by_contra hlt
  have hcard : Module.finrank ℝ U_t + 1 ≤ S.card := Nat.lt_of_not_ge hlt
  choose v hv_mem hv_lt using fun k : S ↦ hS k.1 k.2
  let pts : Option S → U_t := fun o ↦ match o with
    | none => uStar
    | some k => v k
  have hnot_aff : ¬ AffineIndependent ℝ pts := by
    intro haff
    have h1 := haff.finrank_vectorSpan_add_one
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range pts)) ≤ Module.finrank ℝ U_t :=
      Submodule.finrank_le _
    have h3 : Fintype.card (Option S) = S.card + 1 := by
      simp [Fintype.card_option, Fintype.card_coe]
    omega
  obtain ⟨I, z, hzI, hzIc⟩ := Convex.radon_partition hnot_aff
  let A : Set (Option S) := if none ∈ I then I else Iᶜ
  let B : Set (Option S) := if none ∈ I then Iᶜ else I
  have hnoneA : none ∈ A := by
    dsimp only [A]
    split_ifs with h <;> simp [h]
  have hnoneB : none ∉ B := by
    dsimp only [B]
    split_ifs with h <;> simp [h]
  have hB_eq : B = Aᶜ := by
    dsimp only [A, B]
    split_ifs <;> simp
  have hzA : z ∈ convexHull ℝ (pts '' A) := by
    dsimp only [A]
    split_ifs <;> assumption
  have hzB : z ∈ convexHull ℝ (pts '' B) := by
    dsimp only [B]
    split_ifs <;> assumption
  have hpts_U : ∀ o : Option S, pts o ∈ U := fun o ↦ match o with
    | none => hu_mem.1
    | some k => (hv_mem k).1
  have hzU : z ∈ U := by
    refine convexHull_min ?_ hU hzA
    rintro _ ⟨o, _, rfl⟩
    exact hpts_U o
  have hzi : ∀ i : ι, z ∈ f i := by
    intro i
    by_cases hBi : ∃ k : S, k.1 = i ∧ some k ∈ B
    · rcases hBi with ⟨k, rfl, hkB⟩
      have hkA : some k ∉ A := by
        rw [hB_eq] at hkB
        exact hkB
      refine convexHull_min ?_ (hf k.1) hzA
      rintro _ ⟨o, hoA, rfl⟩
      cases o with
      | none => exact mem_iInter.mp hu_mem.2 k.1
      | some k' =>
        have hne : k'.1 ≠ k.1 := by
          intro heq
          apply hkA
          have : k' = k := Subtype.ext heq
          simpa [this] using hoA
        have hmem := mem_iInter.mp (hv_mem k').2 k.1
        exact (mem_iInter.mp hmem) hne.symm
    · refine convexHull_min ?_ (hf i) hzB
      rintro _ ⟨o, hoB, rfl⟩
      cases o with
      | none => exact (hnoneB hoB).elim
      | some k' =>
        have hne : i ≠ k'.1 := by
          intro heq
          exact hBi ⟨k', heq.symm, hoB⟩
        have hmem := mem_iInter.mp (hv_mem k').2 i
        exact (mem_iInter.mp hmem) hne
  have hzF : z ∈ U ∩ ⋂ i, f i := ⟨hzU, mem_iInter.mpr hzi⟩
  have hz_lt : z ∈ {x ∈ U | C x < C uStar} := by
    refine convexHull_min ?_ (hC.convex_lt (C uStar)) hzB
    rintro _ ⟨o, hoB, rfl⟩
    cases o with
    | none => exact (hnoneB hoB).elim
    | some k => exact ⟨(hv_mem k).1, hv_lt k⟩
  exact not_lt_of_ge (hu_min hzF) hz_lt.2

private lemma unique_min_of_strictConvexOn {U_t : Type*} [AddCommGroup U_t] [Module ℝ U_t]
    {U F : Set U_t} {C : U_t → ℝ} (hFU : F ⊆ U) (hF_conv : Convex ℝ F)
    (hC_strict : StrictConvexOn ℝ U C) {u₁ u₂ : U_t}
    (hu₁ : u₁ ∈ F) (hu₂ : u₂ ∈ F) (hmin₁ : IsMinOn C F u₁) (hmin₂ : IsMinOn C F u₂) :
    u₁ = u₂ := by
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ ∈ F :=
    hF_conv hu₁ hu₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := hC_strict.2 (hFU hu₁) (hFU hu₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle1 : C u₁ ≤ C u₂ := hmin₁ hu₂
  have hle2 : C u₂ ≤ C u₁ := hmin₂ hu₁
  have hle_mid : C u₁ ≤ C ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) := hmin₁ hmid_mem
  linarith

private lemma exists_irreducible_finset_opt_aux {U_t : Type*} {N : ℕ}
    [AddCommGroup U_t] [Module ℝ U_t] [FiniteDimensional ℝ U_t]
    {U : Set U_t} (hU : Convex ℝ U) {C : U_t → ℝ} (hC : ConvexOn ℝ U C)
    {f : Fin N → Set U_t} (hf : ∀ i, Convex ℝ (f i))
    {uStar : U_t} (hu_mem : uStar ∈ U ∩ ⋂ i, f i) :
    ∀ k : ℕ, ∀ J : Finset (Fin N), J.card = k →
      IsMinOn C (U ∩ ⋂ i ∈ J, f i) uStar →
      ∃ J' ⊆ J, J'.card ≤ Module.finrank ℝ U_t ∧ IsMinOn C (U ∩ ⋂ i ∈ J', f i) uStar := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro J hJcard hJmin
    by_cases hle : J.card ≤ Module.finrank ℝ U_t
    · exact ⟨J, Subset.rfl, hle, hJmin⟩
    · have hgt : Module.finrank ℝ U_t < J.card := Nat.lt_of_not_ge hle
      have h_eq : U ∩ ⋂ i : J, f i.1 = U ∩ ⋂ i ∈ J, f i := by
        ext x
        simp
      have hu_J : uStar ∈ U ∩ ⋂ i : J, f i.1 := by
        rw [h_eq]
        exact ⟨hu_mem.1, mem_iInter₂.mpr fun i _ ↦ mem_iInter.mp hu_mem.2 i⟩
      have hmin_J : IsMinOn C (U ∩ ⋂ i : J, f i.1) uStar := by
        rw [h_eq]
        exact hJmin
      have hnot_all : ¬ ∀ r ∈ (Finset.univ : Finset J),
          ∃ v ∈ U ∩ ⋂ (i : J) (_ : i ≠ r), f i.1, C v < C uStar := by
        intro hall
        have hbound := card_supportSet_le_finrank hU hC (fun i : J ↦ hf i.1) hu_J hmin_J hall
        rw [Finset.card_univ, Fintype.card_coe] at hbound
        omega
      push Not at hnot_all
      rcases hnot_all with ⟨r, _, hr⟩
      have hmin_erase : IsMinOn C (U ∩ ⋂ i ∈ J.erase r.1, f i) uStar := by
        intro v hv
        refine hr v ⟨hv.1, ?_⟩
        refine mem_iInter.mpr fun i ↦ mem_iInter.mpr fun hne ↦ ?_
        have hne' : i.1 ≠ r.1 := fun heq ↦ hne (Subtype.ext heq)
        exact mem_iInter₂.mp hv.2 i.1 (Finset.mem_erase.mpr ⟨hne', i.2⟩)
      have hlt_card : (J.erase r.1).card < k := by
        rw [← hJcard]
        exact Finset.card_erase_lt_of_mem r.2
      obtain ⟨J', hJ'sub, hJ'card, hJ'min⟩ :=
        ih (J.erase r.1).card hlt_card (J.erase r.1) rfl hmin_erase
      exact ⟨J', hJ'sub.trans (Finset.erase_subset r.1 J), hJ'card, hJ'min⟩

private lemma exists_card_eq_finset_opt {U_t : Type*} {N : ℕ}
    [AddCommGroup U_t] [Module ℝ U_t] [FiniteDimensional ℝ U_t]
    {U : Set U_t} (hU : Convex ℝ U) {C : U_t → ℝ} (hC : ConvexOn ℝ U C)
    {f : Fin N → Set U_t} (hf : ∀ i, Convex ℝ (f i))
    {uStar : U_t} (hu_mem : uStar ∈ U ∩ ⋂ i, f i)
    (hu_min : IsMinOn C (U ∩ ⋂ i, f i) uStar)
    (hmN : Module.finrank ℝ U_t ≤ N) :
    ∃ I : Finset (Fin N), I.card = Module.finrank ℝ U_t ∧
      uStar ∈ U ∩ ⋂ i ∈ I, f i ∧ IsMinOn C (U ∩ ⋂ i ∈ I, f i) uStar := by
  have huniv_eq : U ∩ ⋂ i ∈ (Finset.univ : Finset (Fin N)), f i = U ∩ ⋂ i, f i := by
    ext x
    simp
  have hmin_univ : IsMinOn C (U ∩ ⋂ i ∈ (Finset.univ : Finset (Fin N)), f i) uStar := by
    rw [huniv_eq]
    exact hu_min
  obtain ⟨J, _, hJcard, hJmin⟩ := exists_irreducible_finset_opt_aux hU hC hf hu_mem
    (Finset.univ : Finset (Fin N)).card Finset.univ rfl hmin_univ
  have hm_card : Module.finrank ℝ U_t ≤ Fintype.card (Fin N) := by
    simpa [Fintype.card_fin] using hmN
  obtain ⟨I, hJI, hIcard⟩ := Finset.exists_superset_card_eq hJcard hm_card
  refine ⟨I, hIcard, ⟨hu_mem.1, mem_iInter₂.mpr fun i _ ↦ mem_iInter.mp hu_mem.2 i⟩, ?_⟩
  intro v hv
  refine hJmin ⟨hv.1, mem_iInter₂.mpr fun i hiJ ↦ ?_⟩
  exact mem_iInter₂.mp hv.2 i (hJI hiJ)

end SupportConstraints

/-! ### 2. Analytic Binomial Tail Inequality -/

section AnalyticBound

private lemma finrank_lt_of_sampleComplexityBoundRepaired {ε β : ℝ} {m N : ℕ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β m ≤ (N : ℝ)) :
    m < N := by
  have hlogβ : 0 < Real.log (1 / β) :=
    Real.log_pos ((one_lt_div hβ.1).mpr hβ.2)
  have hlogε : 0 < Real.log (2 / ε) :=
    Real.log_pos ((one_lt_div hε.1).mpr (by linarith [hε.2]))
  have hterm1 : 0 < 2 / ε * Real.log (1 / β) :=
    mul_pos (div_pos (by norm_num) hε.1) hlogβ
  have hterm3 : 0 ≤ 2 * (m : ℝ) / ε * Real.log (2 / ε) :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) hε.1.le) hlogε.le
  rw [sampleComplexityBoundRepaired_apply] at hN
  have hlt : (m : ℝ) < (N : ℝ) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  exact Nat.cast_lt.mp hlt

/-- **Analytic binomial tail inequality** underlying Calafiore–Campi (2006) Theorem 1:
for `ε, β ∈ (0, 1)` and `N ≥ sampleComplexityBoundRepaired ε β m`,
`(Nat.choose N m : ℝ) * (1 - ε) ^ (N - m) ≤ β`. -/
theorem choose_mul_one_sub_pow_le_of_bound {ε β : ℝ} {m N : ℕ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β m ≤ (N : ℝ)) :
    (Nat.choose N m : ℝ) * (1 - ε) ^ (N - m) ≤ β := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1ε_exp : 1 - ε ≤ Real.exp (-ε) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-ε)
  have hlog_inv_β : Real.log (1 / β) = -Real.log β := by
    rw [one_div, Real.log_inv]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [sampleComplexityBoundRepaired_apply] at hN
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero] at hN
    have hlogβ_pos : 0 < Real.log (1 / β) :=
      Real.log_pos ((one_lt_div hβ.1).mpr hβ.2)
    have hmul : 2 * Real.log (1 / β) ≤ ε * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hN hε.1.le
      have hlhs : ε * (2 / ε * Real.log (1 / β)) = 2 * Real.log (1 / β) := by
        field_simp [hε.1.ne']
      linarith
    have hexp_le : (N : ℝ) * (-ε) ≤ Real.log β := by
      rw [hlog_inv_β] at hmul hlogβ_pos
      linarith
    calc
      (1 - ε) ^ N ≤ (Real.exp (-ε)) ^ N := pow_le_pow_left₀ h1ε_pos.le h1ε_exp N
      _ = Real.exp ((N : ℝ) * (-ε)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr hexp_le
      _ = β := Real.exp_log hβ.1
  · have hmN : m < N := finrank_lt_of_sampleComplexityBoundRepaired hε hβ hN
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_trans hm_pos hmN)
    have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hchoose_le : (Nat.choose N m : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
      have hdesc : (Nat.choose N m : ℝ) * (m.factorial : ℝ) ≤ (N : ℝ) ^ m := by
        have hnat : Nat.choose N m * m.factorial ≤ N ^ m := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow N m
        exact_mod_cast hnat
      have hdiv : (Nat.choose N m : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) :=
        (le_div_iff₀ hfact_pos).mpr hdesc
      have hexp_m : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
        Real.pow_div_factorial_le_exp (m : ℝ) hmR_pos.le m
      have hpow_id : (N : ℝ) ^ m / (m.factorial : ℝ) =
          ((m : ℝ) ^ m / (m.factorial : ℝ)) * ((N : ℝ) / (m : ℝ)) ^ m := by
        rw [div_pow]
        field_simp [hmR_pos.ne', hfact_pos.ne']
      have hexp_pow : Real.exp (m : ℝ) * ((N : ℝ) / (m : ℝ)) ^ m =
          (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
        have h1 : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [h1, ← mul_pow, mul_div_assoc]
      calc
        (Nat.choose N m : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) := hdiv
        _ = ((m : ℝ) ^ m / (m.factorial : ℝ)) * ((N : ℝ) / (m : ℝ)) ^ m := hpow_id
        _ ≤ Real.exp (m : ℝ) * ((N : ℝ) / (m : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right hexp_m (pow_nonneg (div_nonneg hNR_pos.le hmR_pos.le) m)
        _ = (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := hexp_pow
    have hpow_exp : (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m =
        Real.exp ((m : ℝ) * (1 + Real.log ((N : ℝ) / (m : ℝ)))) := by
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (div_pos hNR_pos hmR_pos), mul_div_assoc]
    have htail_exp : (1 - ε) ^ (N - m) ≤ Real.exp (-ε * ((N : ℝ) - (m : ℝ))) := by
      calc
        (1 - ε) ^ (N - m) ≤ (Real.exp (-ε)) ^ (N - m) :=
          pow_le_pow_left₀ h1ε_pos.le h1ε_exp (N - m)
        _ = Real.exp (((N - m : ℕ) : ℝ) * (-ε)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-ε * ((N : ℝ) - (m : ℝ))) := by
          rw [Nat.cast_sub hmN.le]
          ring_nf
    have hsplit : (N : ℝ) / (m : ℝ) = (2 / ε) * (ε * (N : ℝ) / (2 * (m : ℝ))) := by
      field_simp [hε.1.ne', hmR_pos.ne']
    have h2ε_pos : 0 < 2 / ε := div_pos (by norm_num) hε.1
    have hx_pos : 0 < ε * (N : ℝ) / (2 * (m : ℝ)) :=
      div_pos (mul_pos hε.1 hNR_pos) (mul_pos (by norm_num) hmR_pos)
    have hlog_split : Real.log ((N : ℝ) / (m : ℝ)) =
        Real.log (2 / ε) + Real.log (ε * (N : ℝ) / (2 * (m : ℝ))) := by
      rw [hsplit, Real.log_mul h2ε_pos.ne' hx_pos.ne']
    have hlog_ub : Real.log (ε * (N : ℝ) / (2 * (m : ℝ))) ≤
        ε * (N : ℝ) / (2 * (m : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos hx_pos
    have hN_scaled : Real.log (1 / β) + ε * (m : ℝ) + (m : ℝ) * Real.log (2 / ε) ≤
        ε * (N : ℝ) / 2 := by
      rw [sampleComplexityBoundRepaired_apply] at hN
      have h := mul_le_mul_of_nonneg_left hN (div_nonneg hε.1.le (by norm_num : (0 : ℝ) ≤ 2))
      have hlhs : ε / 2 * (2 / ε * Real.log (1 / β) + 2 * (m : ℝ) +
            2 * (m : ℝ) / ε * Real.log (2 / ε)) =
          Real.log (1 / β) + ε * (m : ℝ) + (m : ℝ) * Real.log (2 / ε) := by
        field_simp [hε.1.ne']
      linarith
    have hexp_ineq : (m : ℝ) * (1 + Real.log ((N : ℝ) / (m : ℝ))) +
        (-ε * ((N : ℝ) - (m : ℝ))) ≤ Real.log β := by
      have hstep : (m : ℝ) * (1 + Real.log ((N : ℝ) / (m : ℝ))) ≤
          (m : ℝ) * Real.log (2 / ε) + ε * (N : ℝ) / 2 := by
        rw [hlog_split]
        have h1 : (m : ℝ) * (1 + (Real.log (2 / ε) + Real.log (ε * (N : ℝ) / (2 * (m : ℝ))))) ≤
            (m : ℝ) * (1 + (Real.log (2 / ε) + (ε * (N : ℝ) / (2 * (m : ℝ)) - 1))) := by
          gcongr
        have h2 : (m : ℝ) * (1 + (Real.log (2 / ε) + (ε * (N : ℝ) / (2 * (m : ℝ)) - 1))) =
            (m : ℝ) * Real.log (2 / ε) + ε * (N : ℝ) / 2 := by
          field_simp [hmR_pos.ne']
          ring
        linarith
      rw [hlog_inv_β] at hN_scaled
      linarith
    calc
      (Nat.choose N m : ℝ) * (1 - ε) ^ (N - m)
        ≤ (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m * Real.exp (-ε * ((N : ℝ) - (m : ℝ))) :=
          mul_le_mul hchoose_le htail_exp (pow_nonneg h1ε_pos.le _)
            (pow_nonneg (div_nonneg (mul_nonneg (Real.exp_pos 1).le hNR_pos.le) hmR_pos.le) m)
      _ = Real.exp ((m : ℝ) * (1 + Real.log ((N : ℝ) / (m : ℝ))) +
            (-ε * ((N : ℝ) - (m : ℝ)))) := by
          rw [hpow_exp, ← Real.exp_add]
      _ ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr hexp_ineq
      _ = β := Real.exp_log hβ.1

end AnalyticBound

/-! ### 3. Regularized Loss, Borel Measurability, and Product-Measure Conditioning -/

section MeasurabilityAndConditioning

private noncomputable def regLoss {U_t D_t : Type*} {U : Set U_t}
    (D : Set D_t) (L : U_t → D_t → ℝ) (u : U) (d : D_t) : ℝ := by
  classical
  exact if d ∈ D then L u.1 d else 0

private lemma regLoss_of_mem {U_t D_t : Type*} {U : Set U_t} {D : Set D_t}
    {L : U_t → D_t → ℝ} (u : U) {d : D_t} (hd : d ∈ D) :
    regLoss D L u d = L u.1 d := by
  classical
  simp [regLoss, hd]

private lemma regLoss_of_notMem {U_t D_t : Type*} {U : Set U_t} {D : Set D_t}
    {L : U_t → D_t → ℝ} (u : U) {d : D_t} (hd : d ∉ D) :
    regLoss D L u d = 0 := by
  classical
  simp [regLoss, hd]

private lemma continuous_regLoss_left {U_t D_t : Type*} [TopologicalSpace U_t]
    [AddCommMonoid U_t] [Module ℝ U_t] {U : Set U_t} {D : Set D_t} {C : U_t → ℝ}
    {L : U_t → D_t → ℝ} (hDesign : IsConvexControlDesign U D C L) (d : D_t) :
    Continuous (fun u : U ↦ regLoss D L u d) := by
  have hD := (isConvexControlDesign_iff U D C L).mp hDesign
  by_cases hd : d ∈ D
  · have heq : (fun u : U ↦ regLoss D L u d) = U.domRestrict (fun u ↦ L u d) := by
      ext u
      exact regLoss_of_mem u hd
    rw [heq]
    exact (hD.2.2.2 d hd).1.domRestrict
  · have heq : (fun u : U ↦ regLoss D L u d) = fun _ ↦ (0 : ℝ) := by
      ext u
      exact regLoss_of_notMem u hd
    rw [heq]
    exact continuous_const

private lemma measurable_regLoss_right {U_t D_t : Type*} [MeasurableSpace D_t]
    {U : Set U_t} {D : Set D_t} {L : U_t → D_t → ℝ}
    (hD_meas : MeasurableSet D) (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d)) (u : U) :
    Measurable (fun d : D_t ↦ regLoss D L u d) := by
  classical
  have heq : (fun d : D_t ↦ regLoss D L u d) = D.piecewise (fun d ↦ L u.1 d) (fun _ ↦ 0) := by
    ext d
    by_cases hd : d ∈ D
    · simp [regLoss_of_mem u hd, Set.piecewise_eq_of_mem _ _ _ hd]
    · simp [regLoss_of_notMem u hd, Set.piecewise_eq_of_notMem _ _ _ hd]
  rw [heq]
  exact Measurable.piecewise hD_meas (hL_meas u.1 u.2) measurable_const

private lemma violationProb_eq_regLoss {U_t D_t : Type*} [MeasurableSpace D_t]
    (P : Measure D_t) (D : Set D_t) (L : U_t → D_t → ℝ) {U : Set U_t} (u : U) :
    violationProb P D L u.1 = P.real {d : D_t | 0 < regLoss D L u d} := by
  rw [violationProb_def]
  congr 1
  ext d
  by_cases hd : d ∈ D
  · simp [hd, regLoss_of_mem u hd]
  · simp [hd, regLoss_of_notMem u hd]

private lemma measurable_regLoss_joint {U_t D_t : Type*}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    [MeasurableSpace U_t] [BorelSpace U_t] [MeasurableSpace D_t]
    {U : Set U_t} {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hD_meas : MeasurableSet D) (hDesign : IsConvexControlDesign U D C L)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d)) {q : ℕ → U} (hq : DenseRange q) :
    Measurable (fun p : U × D_t ↦ regLoss D L p.1 p.2) :=
  MeasureTheory.measurable_of_continuous_left_of_measurable_denseSeq hq
    (continuous_regLoss_left hDesign) (fun k ↦ measurable_regLoss_right hD_meas hL_meas (q k))

private lemma measurable_violationProb_subtype {U_t D_t : Type*}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    [MeasurableSpace U_t] [BorelSpace U_t] [MeasurableSpace D_t]
    {P : Measure D_t} [IsProbabilityMeasure P]
    {U : Set U_t} {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hD_meas : MeasurableSet D) (hDesign : IsConvexControlDesign U D C L)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d)) {q : ℕ → U} (hq : DenseRange q) :
    Measurable (fun u : U ↦ violationProb P D L u.1) := by
  have hjoint := measurable_regLoss_joint hD_meas hDesign hL_meas hq
  let S : Set (U × D_t) := {p | 0 < regLoss D L p.1 p.2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hjoint
  have hind_meas : Measurable (S.indicator (fun _ : U × D_t ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS_meas
  have hlint_meas : Measurable (fun u : U ↦ ∫⁻ d, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, d) ∂P) :=
    hind_meas.lintegral_prod_right'
  have heq : (fun u : U ↦ violationProb P D L u.1) =
      fun u : U ↦ (∫⁻ d, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, d) ∂P).toReal := by
    ext u
    rw [violationProb_eq_regLoss, Measure.real]
    congr 1
    have hmeas_u : MeasurableSet {d : D_t | 0 < regLoss D L u d} :=
      measurableSet_lt measurable_const (measurable_regLoss_right hD_meas hL_meas u)
    rw [← lintegral_indicator_one hmeas_u]
    refine lintegral_congr fun d ↦ ?_
    by_cases h : 0 < regLoss D L u d
    · have hS_mem : (u, d) ∈ S := h
      simp [S, h, hS_mem]
    · have hS_not : (u, d) ∉ S := h
      simp [S, h, hS_not]
  rw [heq]
  exact ENNReal.measurable_toReal.comp hlint_meas

private def regFeas {U_t D_t : Type*} {N : ℕ} (U : Set U_t) (D : Set D_t)
    (L : U_t → D_t → ℝ) (I : Finset (Fin N)) (ω : Fin N → D_t) : Set U :=
  {u : U | ∀ i ∈ I, regLoss D L u (ω i) ≤ 0}

private lemma isClosed_regFeas {U_t D_t : Type*} {N : ℕ} [TopologicalSpace U_t]
    [AddCommMonoid U_t] [Module ℝ U_t] {U : Set U_t} {D : Set D_t} {C : U_t → ℝ}
    {L : U_t → D_t → ℝ} (hDesign : IsConvexControlDesign U D C L)
    (I : Finset (Fin N)) (ω : Fin N → D_t) :
    IsClosed (regFeas U D L I ω) := by
  have heq : regFeas U D L I ω =
      ⋂ i ∈ I, (fun u : U ↦ regLoss D L u (ω i)) ⁻¹' Set.Iic 0 := by
    ext u
    simp [regFeas]
  rw [heq]
  exact isClosed_biInter fun i _ ↦ isClosed_Iic.preimage (continuous_regLoss_left hDesign (ω i))

private lemma convex_val_image_regFeas {U_t D_t : Type*} {N : ℕ} [TopologicalSpace U_t]
    [AddCommMonoid U_t] [Module ℝ U_t] {U : Set U_t} {D : Set D_t} {C : U_t → ℝ}
    {L : U_t → D_t → ℝ} (hDesign : IsConvexControlDesign U D C L)
    (I : Finset (Fin N)) (ω : Fin N → D_t) :
    Convex ℝ ((Subtype.val : U → U_t) '' regFeas U D L I ω) := by
  classical
  have hD := (isConvexControlDesign_iff U D C L).mp hDesign
  have heq : (Subtype.val : U → U_t) '' regFeas U D L I ω =
      U ∩ ⋂ i ∈ I, {u ∈ U | (if ω i ∈ D then L u (ω i) else 0) ≤ 0} := by
    ext u
    simp only [mem_image, regFeas, mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hu, h⟩
      refine ⟨hu, fun i hi ↦ ⟨hu, ?_⟩⟩
      have h' := h i hi
      by_cases hd : ω i ∈ D
      · simpa [hd, regLoss_of_mem ⟨u, hu⟩ hd] using h'
      · simp [hd]
    · rintro ⟨hu, h⟩
      refine ⟨hu, fun i hi ↦ ?_⟩
      have h' := (h i hi).2
      by_cases hd : ω i ∈ D
      · simpa [hd, regLoss_of_mem ⟨u, hu⟩ hd] using h'
      · simp [regLoss_of_notMem ⟨u, hu⟩ hd]
  rw [heq]
  refine hD.1.inter (convex_iInter fun i ↦ convex_iInter fun _ ↦ ?_)
  by_cases hd : ω i ∈ D
  · simpa [hd] using (hD.2.2.2 (ω i) hd).2.convex_le 0
  · simpa [hd] using hD.1

private lemma regFeas_nonempty_iff_dense {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    {U : Set U_t} (hU_comp : IsCompact U) {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hDesign : IsConvexControlDesign U D C L) {q : ℕ → U} (hq : DenseRange q)
    (I : Finset (Fin N)) (ω : Fin N → D_t) :
    (regFeas U D L I ω).Nonempty ↔
      ∀ n : ℕ, ∃ k : ℕ, ∀ i ∈ I, regLoss D L (q k) (ω i) < 1 / ((n : ℝ) + 1) := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  constructor
  · rintro ⟨u, hu⟩ n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
    let W : Set U := ⋂ i ∈ I, {v : U | regLoss D L v (ω i) < 1 / ((n : ℝ) + 1)}
    have hW_open : IsOpen W := isOpen_biInter_finset fun i _ ↦
      isOpen_Iio.preimage (continuous_regLoss_left hDesign (ω i))
    have huW : u ∈ W := mem_iInter₂.mpr fun i hi ↦ lt_of_le_of_lt (hu i hi) hpos
    obtain ⟨k, hkW⟩ := hq.exists_mem_open hW_open ⟨u, huW⟩
    exact ⟨k, mem_iInter₂.mp hkW⟩
  · intro hall
    choose k hk using hall
    obtain ⟨u, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (q (k n)))
    refine ⟨u, fun i hi ↦ ?_⟩
    have hlim_L : Tendsto (fun n ↦ regLoss D L (q (k (φ n))) (ω i)) atTop
        (𝓝 (regLoss D L u (ω i))) :=
      ((continuous_regLoss_left hDesign (ω i)).tendsto u).comp hφ_lim
    have hlim_rhs : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto' hlim_L hlim_rhs fun n ↦ (hk (φ n) i hi).le

private lemma measurableSet_regFeas_nonempty {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    [MeasurableSpace D_t] {U : Set U_t} (hU_comp : IsCompact U)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hD_meas : MeasurableSet D) (hDesign : IsConvexControlDesign U D C L)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    {q : ℕ → U} (hq : DenseRange q) (I : Finset (Fin N)) :
    MeasurableSet {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty} := by
  have heq : {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋂ i ∈ I,
        {ω : Fin N → D_t | regLoss D L (q k) (ω i) < 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp [regFeas_nonempty_iff_dense hU_comp hDesign hq]
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
    Finset.measurableSet_biInter I fun i _ ↦ ?_
  exact measurableSet_lt
    ((measurable_regLoss_right hD_meas hL_meas (q k)).comp (measurable_pi_apply i))
    measurable_const

private noncomputable def regMinVal {U_t D_t : Type*} {N : ℕ} (U : Set U_t) (D : Set D_t)
    (C : U_t → ℝ) (L : U_t → D_t → ℝ) (I : Finset (Fin N)) (ω : Fin N → D_t) : ℝ := by
  classical
  exact if (regFeas U D L I ω).Nonempty then
    sInf ((fun u : U ↦ C u.1) '' regFeas U D L I ω)
  else 0

private lemma exists_min_regFeas {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    {U : Set U_t} (hU_comp : IsCompact U) {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hDesign : IsConvexControlDesign U D C L) (hC_cont : ContinuousOn C U)
    (I : Finset (Fin N)) (ω : Fin N → D_t) (hne : (regFeas U D L I ω).Nonempty) :
    ∃ u ∈ regFeas U D L I ω, IsMinOn (fun v : U ↦ C v.1) (regFeas U D L I ω) u := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  have hcomp : IsCompact (regFeas U D L I ω) := (isClosed_regFeas hDesign I ω).isCompact
  exact hcomp.exists_isMinOn hne hC_cont.domRestrict.continuousOn

private lemma regMinVal_eq_of_isMinOn {U_t D_t : Type*} {N : ℕ} {U : Set U_t} {D : Set D_t}
    {C : U_t → ℝ} {L : U_t → D_t → ℝ} {I : Finset (Fin N)} {ω : Fin N → D_t} {u : U}
    (hu : u ∈ regFeas U D L I ω) (hmin : IsMinOn (fun v : U ↦ C v.1) (regFeas U D L I ω) u) :
    regMinVal U D C L I ω = C u.1 := by
  classical
  have hne : (regFeas U D L I ω).Nonempty := ⟨u, hu⟩
  simp only [regMinVal, hne, ↓reduceIte]
  exact IsLeast.csInf_eq ⟨⟨u, hu, rfl⟩, fun _ ⟨v, hv, hvu⟩ ↦ hvu ▸ hmin hv⟩

private lemma regMinVal_le_iff_dense {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    {U : Set U_t} (hU_comp : IsCompact U) {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hDesign : IsConvexControlDesign U D C L) (hC_cont : ContinuousOn C U)
    {q : ℕ → U} (hq : DenseRange q) (I : Finset (Fin N)) (ω : Fin N → D_t) (t : ℝ) :
    ((regFeas U D L I ω).Nonempty ∧ regMinVal U D C L I ω ≤ t) ↔
      ∀ n : ℕ, ∃ k : ℕ, C (q k).1 < t + 1 / ((n : ℝ) + 1) ∧
        ∀ i ∈ I, regLoss D L (q k) (ω i) < 1 / ((n : ℝ) + 1) := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  constructor
  · rintro ⟨hne, hle⟩ n
    obtain ⟨u, hu, hmin⟩ := exists_min_regFeas hU_comp hDesign hC_cont I ω hne
    rw [regMinVal_eq_of_isMinOn hu hmin] at hle
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
    let W : Set U := {v : U | C v.1 < t + 1 / ((n : ℝ) + 1)} ∩
      ⋂ i ∈ I, {v : U | regLoss D L v (ω i) < 1 / ((n : ℝ) + 1)}
    have hW_open : IsOpen W :=
      (isOpen_Iio.preimage hC_cont.domRestrict).inter
        (isOpen_biInter_finset fun i _ ↦
          isOpen_Iio.preimage (continuous_regLoss_left hDesign (ω i)))
    have huW : u ∈ W :=
      ⟨lt_add_of_le_of_pos hle hpos, mem_iInter₂.mpr fun i hi ↦ lt_of_le_of_lt (hu i hi) hpos⟩
    obtain ⟨k, hkW⟩ := hq.exists_mem_open hW_open ⟨u, huW⟩
    exact ⟨k, hkW.1, mem_iInter₂.mp hkW.2⟩
  · intro hall
    choose k hkC hkL using hall
    obtain ⟨u, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (q (k n)))
    have hlim_inv : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).comp hφ_mono.tendsto_atTop
    have hu_feas : u ∈ regFeas U D L I ω := fun i hi ↦ by
      have hlim_L : Tendsto (fun n ↦ regLoss D L (q (k (φ n))) (ω i)) atTop
          (𝓝 (regLoss D L u (ω i))) :=
        ((continuous_regLoss_left hDesign (ω i)).tendsto u).comp hφ_lim
      exact le_of_tendsto_of_tendsto' hlim_L hlim_inv fun n ↦ (hkL (φ n) i hi).le
    have hCu_le : C u.1 ≤ t := by
      have hlim_C : Tendsto (fun n ↦ C (q (k (φ n))).1) atTop (𝓝 (C u.1)) :=
        (hC_cont.domRestrict.tendsto u).comp hφ_lim
      have hlim_t : Tendsto (fun n ↦ t + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.add hlim_inv
      exact le_of_tendsto_of_tendsto' hlim_C hlim_t fun n ↦ (hkC (φ n)).le
    have hne : (regFeas U D L I ω).Nonempty := ⟨u, hu_feas⟩
    obtain ⟨uStar, huStar, hmin⟩ := exists_min_regFeas hU_comp hDesign hC_cont I ω hne
    rw [regMinVal_eq_of_isMinOn huStar hmin]
    exact ⟨hne, (hmin hu_feas).trans hCu_le⟩

private lemma measurable_regMinVal {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    [MeasurableSpace D_t] {U : Set U_t} (hU_comp : IsCompact U)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hD_meas : MeasurableSet D) (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    {q : ℕ → U} (hq : DenseRange q) (I : Finset (Fin N)) :
    Measurable (regMinVal U D C L I) := by
  refine measurable_of_Iic fun t ↦ ?_
  have hmeas_and : MeasurableSet {ω : Fin N → D_t |
      (regFeas U D L I ω).Nonempty ∧ regMinVal U D C L I ω ≤ t} := by
    have heq : {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty ∧ regMinVal U D C L I ω ≤ t} =
        ⋂ n : ℕ, ⋃ k : ℕ,
          ({ω : Fin N → D_t | C (q k).1 < t + 1 / ((n : ℝ) + 1)} ∩
            ⋂ i ∈ I, {ω : Fin N → D_t | regLoss D L (q k) (ω i) < 1 / ((n : ℝ) + 1)}) := by
      ext ω
      simp [regMinVal_le_iff_dense hU_comp hDesign hC_cont hq]
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.inter (MeasurableSet.const _) (Finset.measurableSet_biInter I fun i _ ↦ ?_)
    exact measurableSet_lt
      ((measurable_regLoss_right hD_meas hL_meas (q k)).comp (measurable_pi_apply i))
      measurable_const
  have hmeas_ne := measurableSet_regFeas_nonempty hU_comp hD_meas hDesign hL_meas hq I
  by_cases ht : 0 ≤ t
  · have heq : regMinVal U D C L I ⁻¹' Set.Iic t =
        {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty ∧ regMinVal U D C L I ω ≤ t} ∪
          {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty}ᶜ := by
      ext ω
      by_cases hne : (regFeas U D L I ω).Nonempty
      · simp [hne]
      · classical
        simp [regMinVal, hne, ht]
    rw [heq]
    exact hmeas_and.union hmeas_ne.compl
  · have heq : regMinVal U D C L I ⁻¹' Set.Iic t =
        {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty ∧ regMinVal U D C L I ω ≤ t} := by
      ext ω
      by_cases hne : (regFeas U D L I ω).Nonempty
      · simp [hne]
      · classical
        simp [regMinVal, hne, ht]
    rw [heq]
    exact hmeas_and

private noncomputable def regMinSel {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    {U : Set U_t} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hDesign : IsConvexControlDesign U D C L) (hC_cont : ContinuousOn C U)
    (I : Finset (Fin N)) (ω : Fin N → D_t) : U := by
  classical
  exact if hne : (regFeas U D L I ω).Nonempty then
    Classical.choose (exists_min_regFeas hU_comp hDesign hC_cont I ω hne)
  else ⟨hU_ne.some, hU_ne.some_mem⟩

private lemma regMinSel_spec {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    {U : Set U_t} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hDesign : IsConvexControlDesign U D C L) (hC_cont : ContinuousOn C U)
    (I : Finset (Fin N)) {ω : Fin N → D_t} (hne : (regFeas U D L I ω).Nonempty) :
    regMinSel hU_comp hU_ne hDesign hC_cont I ω ∈ regFeas U D L I ω ∧
      IsMinOn (fun v : U ↦ C v.1) (regFeas U D L I ω)
        (regMinSel hU_comp hU_ne hDesign hC_cont I ω) := by
  classical
  simp only [regMinSel, hne, ↓reduceDIte]
  exact Classical.choose_spec (exists_min_regFeas hU_comp hDesign hC_cont I ω hne)

private lemma regMinSel_unique {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    {U : Set U_t} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hDesign : IsConvexControlDesign U D C L) (hC_cont : ContinuousOn C U)
    (hC_strict : StrictConvexOn ℝ U C) (I : Finset (Fin N)) {ω : Fin N → D_t}
    {u : U} (hu : u ∈ regFeas U D L I ω)
    (hmin : IsMinOn (fun v : U ↦ C v.1) (regFeas U D L I ω) u) :
    regMinSel hU_comp hU_ne hDesign hC_cont I ω = u := by
  have hne : (regFeas U D L I ω).Nonempty := ⟨u, hu⟩
  obtain ⟨hsel_mem, hsel_min⟩ := regMinSel_spec hU_comp hU_ne hDesign hC_cont I hne
  apply Subtype.ext
  refine unique_min_of_strictConvexOn (F := (Subtype.val : U → U_t) '' regFeas U D L I ω)
    (fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.2) (convex_val_image_regFeas hDesign I ω) hC_strict
    ⟨_, hsel_mem, rfl⟩ ⟨_, hu, rfl⟩ ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact hsel_min hv
  · rintro _ ⟨v, hv, rfl⟩
    exact hmin hv

private lemma regMinSel_eq_of_eqOn {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    {U : Set U_t} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hDesign : IsConvexControlDesign U D C L) (hC_cont : ContinuousOn C U)
    (hC_strict : StrictConvexOn ℝ U C)
    (I : Finset (Fin N)) {ω₁ ω₂ : Fin N → D_t} (h : ∀ i ∈ I, ω₁ i = ω₂ i) :
    regMinSel hU_comp hU_ne hDesign hC_cont I ω₁ =
      regMinSel hU_comp hU_ne hDesign hC_cont I ω₂ := by
  have hF : regFeas U D L I ω₁ = regFeas U D L I ω₂ := by
    ext u
    simp only [regFeas, mem_ofPred_eq]
    exact forall₂_congr fun i hi ↦ by rw [h i hi]
  classical
  by_cases hne₁ : (regFeas U D L I ω₁).Nonempty
  · have hne₂ : (regFeas U D L I ω₂).Nonempty := hF ▸ hne₁
    obtain ⟨hmem₂, hmin₂⟩ := regMinSel_spec hU_comp hU_ne hDesign hC_cont I hne₂
    rw [← hF] at hmem₂ hmin₂
    exact regMinSel_unique hU_comp hU_ne hDesign hC_cont hC_strict I hmem₂ hmin₂
  · have hne₂ : ¬ (regFeas U D L I ω₂).Nonempty := hF ▸ hne₁
    simp only [regMinSel, hne₁, hne₂, ↓reduceDIte]

private lemma regMinSel_mem_closed_iff_dense {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    {U : Set U_t} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hDesign : IsConvexControlDesign U D C L) (hC_cont : ContinuousOn C U)
    (hC_strict : StrictConvexOn ℝ U C) {q : ℕ → U} (hq : DenseRange q)
    (I : Finset (Fin N)) {K : Set U} (hK_closed : IsClosed K) (hK_ne : K.Nonempty)
    (ω : Fin N → D_t) :
    ((regFeas U D L I ω).Nonempty ∧ regMinSel hU_comp hU_ne hDesign hC_cont I ω ∈ K) ↔
      ∀ n : ℕ, ∃ k : ℕ,
        Metric.infDist (q k) K < 1 / ((n : ℝ) + 1) ∧
        C (q k).1 < regMinVal U D C L I ω + 1 / ((n : ℝ) + 1) ∧
        ∀ i ∈ I, regLoss D L (q k) (ω i) < 1 / ((n : ℝ) + 1) := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
  constructor
  · rintro ⟨hne, huK⟩ n
    set u := regMinSel hU_comp hU_ne hDesign hC_cont I ω
    obtain ⟨hu_feas, hu_min⟩ := regMinSel_spec hU_comp hU_ne hDesign hC_cont I hne
    have hval : regMinVal U D C L I ω = C u.1 := regMinVal_eq_of_isMinOn hu_feas hu_min
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
    let W : Set U := {v : U | Metric.infDist v K < 1 / ((n : ℝ) + 1)} ∩
      ({v : U | C v.1 < regMinVal U D C L I ω + 1 / ((n : ℝ) + 1)} ∩
        ⋂ i ∈ I, {v : U | regLoss D L v (ω i) < 1 / ((n : ℝ) + 1)})
    have hW_open : IsOpen W :=
      (isOpen_Iio.preimage (Metric.continuous_infDist_pt K)).inter
        ((isOpen_Iio.preimage hC_cont.domRestrict).inter
          (isOpen_biInter_finset fun i _ ↦
            isOpen_Iio.preimage (continuous_regLoss_left hDesign (ω i))))
    have huW : u ∈ W :=
      ⟨by simpa [Metric.infDist_zero_of_mem huK] using hpos,
        lt_add_of_le_of_pos hval.ge hpos,
        mem_iInter₂.mpr fun i hi ↦ lt_of_le_of_lt (hu_feas i hi) hpos⟩
    obtain ⟨k, hkW⟩ := hq.exists_mem_open hW_open ⟨u, huW⟩
    exact ⟨k, hkW.1, hkW.2.1, mem_iInter₂.mp hkW.2.2⟩
  · intro hall
    choose k hkK hkC hkL using hall
    obtain ⟨u, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (q (k n)))
    have hlim_inv : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).comp hφ_mono.tendsto_atTop
    have hu_feas : u ∈ regFeas U D L I ω := fun i hi ↦ by
      have hlim_L : Tendsto (fun n ↦ regLoss D L (q (k (φ n))) (ω i)) atTop
          (𝓝 (regLoss D L u (ω i))) :=
        ((continuous_regLoss_left hDesign (ω i)).tendsto u).comp hφ_lim
      exact le_of_tendsto_of_tendsto' hlim_L hlim_inv fun n ↦ (hkL (φ n) i hi).le
    have hne : (regFeas U D L I ω).Nonempty := ⟨u, hu_feas⟩
    obtain ⟨hsel_mem, hsel_min⟩ := regMinSel_spec hU_comp hU_ne hDesign hC_cont I hne
    have hval : regMinVal U D C L I ω =
        C (regMinSel hU_comp hU_ne hDesign hC_cont I ω).1 :=
      regMinVal_eq_of_isMinOn hsel_mem hsel_min
    have hCu_le : C u.1 ≤ C (regMinSel hU_comp hU_ne hDesign hC_cont I ω).1 := by
      have hlim_C : Tendsto (fun n ↦ C (q (k (φ n))).1) atTop (𝓝 (C u.1)) :=
        (hC_cont.domRestrict.tendsto u).comp hφ_lim
      have hlim_rhs : Tendsto (fun n ↦ regMinVal U D C L I ω + 1 / ((φ n : ℝ) + 1)) atTop
          (𝓝 (regMinVal U D C L I ω)) := by
        simpa using tendsto_const_nhds.add hlim_inv
      rw [← hval]
      exact le_of_tendsto_of_tendsto' hlim_C hlim_rhs fun n ↦ (hkC (φ n)).le
    have hu_min : IsMinOn (fun v : U ↦ C v.1) (regFeas U D L I ω) u := fun v hv ↦
      hCu_le.trans (hsel_min hv)
    have hu_eq : regMinSel hU_comp hU_ne hDesign hC_cont I ω = u :=
      regMinSel_unique hU_comp hU_ne hDesign hC_cont hC_strict I hu_feas hu_min
    have hdist_zero : Metric.infDist u K = 0 := by
      have hlim_d : Tendsto (fun n ↦ Metric.infDist (q (k (φ n))) K) atTop
          (𝓝 (Metric.infDist u K)) :=
        ((Metric.continuous_infDist_pt K).tendsto u).comp hφ_lim
      exact le_antisymm
        (le_of_tendsto_of_tendsto' hlim_d hlim_inv fun n ↦ (hkK (φ n)).le)
        Metric.infDist_nonneg
    have huK : u ∈ K := by
      have hcl : u ∈ closure K := (Metric.mem_closure_iff_infDist_zero hK_ne).mpr hdist_zero
      rwa [hK_closed.closure_eq] at hcl
    exact ⟨hne, hu_eq ▸ huK⟩

private lemma measurable_regMinSel {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    [MeasurableSpace U_t] [BorelSpace U_t] [MeasurableSpace D_t]
    {U : Set U_t} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hD_meas : MeasurableSet D) (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    {q : ℕ → U} (hq : DenseRange q) (I : Finset (Fin N)) :
    Measurable (regMinSel hU_comp hU_ne hDesign hC_cont I) := by
  refine measurable_of_isClosed fun K hK_closed ↦ ?_
  have hmeas_ne := measurableSet_regFeas_nonempty hU_comp hD_meas hDesign hL_meas hq I
  have hmeas_val := measurable_regMinVal hU_comp hD_meas hDesign hC_cont hL_meas hq I
  have hmeas_and : MeasurableSet {ω : Fin N → D_t |
      (regFeas U D L I ω).Nonempty ∧ regMinSel hU_comp hU_ne hDesign hC_cont I ω ∈ K} := by
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simp
    · have heq : {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty ∧
            regMinSel hU_comp hU_ne hDesign hC_cont I ω ∈ K} =
          ⋂ n : ℕ, ⋃ k : ℕ,
            ({ω : Fin N → D_t | Metric.infDist (q k) K < 1 / ((n : ℝ) + 1)} ∩
              ({ω : Fin N → D_t | C (q k).1 < regMinVal U D C L I ω + 1 / ((n : ℝ) + 1)} ∩
                ⋂ i ∈ I, {ω : Fin N → D_t | regLoss D L (q k) (ω i) < 1 / ((n : ℝ) + 1)})) := by
        ext ω
        simp [regMinSel_mem_closed_iff_dense hU_comp hU_ne hDesign hC_cont hC_strict hq I
          hK_closed hK_ne]
      rw [heq]
      refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
        (MeasurableSet.const _).inter
          ((measurableSet_lt measurable_const (hmeas_val.add measurable_const)).inter
            (Finset.measurableSet_biInter I fun i _ ↦ ?_))
      exact measurableSet_lt
        ((measurable_regLoss_right hD_meas hL_meas (q k)).comp (measurable_pi_apply i))
        measurable_const
  let u₀ : U := ⟨hU_ne.some, hU_ne.some_mem⟩
  by_cases hu₀ : u₀ ∈ K
  · have heq : regMinSel hU_comp hU_ne hDesign hC_cont I ⁻¹' K =
        {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty ∧
            regMinSel hU_comp hU_ne hDesign hC_cont I ω ∈ K} ∪
          {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty}ᶜ := by
      ext ω
      by_cases hne : (regFeas U D L I ω).Nonempty
      · simp [hne]
      · classical
        simp [regMinSel, hne, u₀, hu₀]
    rw [heq]
    exact hmeas_and.union hmeas_ne.compl
  · have heq : regMinSel hU_comp hU_ne hDesign hC_cont I ⁻¹' K =
        {ω : Fin N → D_t | (regFeas U D L I ω).Nonempty ∧
            regMinSel hU_comp hU_ne hDesign hC_cont I ω ∈ K} := by
      ext ω
      by_cases hne : (regFeas U D L I ω).Nonempty
      · simp [hne]
      · classical
        simp [regMinSel, hne, u₀, hu₀]
    rw [heq]
    exact hmeas_and

private def badSubEvent {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t] [MeasurableSpace D_t]
    (P : Measure D_t) {U : Set U_t} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hDesign : IsConvexControlDesign U D C L) (hC_cont : ContinuousOn C U)
    (ε : ℝ) (I : Finset (Fin N)) : Set (Fin N → D_t) :=
  {ω | (regFeas U D L I ω).Nonempty ∧
    (∀ j : Fin N, regLoss D L (regMinSel hU_comp hU_ne hDesign hC_cont I ω) (ω j) ≤ 0) ∧
    ε ≤ violationProb P D L (regMinSel hU_comp hU_ne hDesign hC_cont I ω).1}

private lemma measurableSet_badSubEvent {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    [MeasurableSpace U_t] [BorelSpace U_t] [MeasurableSpace D_t]
    {P : Measure D_t} [IsProbabilityMeasure P]
    {U : Set U_t} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hD_meas : MeasurableSet D) (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    {q : ℕ → U} (hq : DenseRange q) (ε : ℝ) (I : Finset (Fin N)) :
    MeasurableSet (badSubEvent P hU_comp hU_ne hDesign hC_cont ε I) := by
  have hne := measurableSet_regFeas_nonempty hU_comp hD_meas hDesign hL_meas hq I
  have hsel := measurable_regMinSel hU_comp hU_ne hD_meas hDesign hC_cont hC_strict hL_meas hq I
  have hjoint := measurable_regLoss_joint hD_meas hDesign hL_meas hq
  have hV := measurable_violationProb_subtype (P := P) hD_meas hDesign hL_meas hq
  have hfeas : MeasurableSet
      {ω : Fin N → D_t | ∀ j : Fin N,
        regLoss D L (regMinSel hU_comp hU_ne hDesign hC_cont I ω) (ω j) ≤ 0} := by
    have heq : {ω : Fin N → D_t | ∀ j : Fin N,
          regLoss D L (regMinSel hU_comp hU_ne hDesign hC_cont I ω) (ω j) ≤ 0} =
        ⋂ j : Fin N, {ω : Fin N → D_t |
          regLoss D L (regMinSel hU_comp hU_ne hDesign hC_cont I ω) (ω j) ≤ 0} := by
      ext ω
      simp
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    exact measurableSet_le
      (hjoint.comp (hsel.prodMk (measurable_pi_apply j))) measurable_const
  have hviol : MeasurableSet
      {ω : Fin N → D_t |
        ε ≤ violationProb P D L (regMinSel hU_comp hU_ne hDesign hC_cont I ω).1} :=
    measurableSet_le measurable_const (hV.comp hsel)
  exact hne.inter (hfeas.inter hviol)

private lemma measure_badSubEvent_le {U_t D_t : Type*} {N m : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t]
    [MeasurableSpace U_t] [BorelSpace U_t] [MeasurableSpace D_t]
    {P : Measure D_t} [IsProbabilityMeasure P]
    {U : Set U_t} (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0) (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    {q : ℕ → U} (hq : DenseRange q) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {I : Finset (Fin N)} (hI : I.card = m) :
    Measure.pi (fun _ : Fin N ↦ P) (badSubEvent P hU_comp hU_ne hDesign hC_cont ε I) ≤
      ENNReal.ofReal ((1 - ε) ^ (N - m)) := by
  classical
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hPDc
  obtain ⟨d₀, _⟩ := hD_ne
  let p : Fin N → Prop := fun i ↦ i ∉ I
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ D_t) p
  have hE_meas :=
    measurableSet_badSubEvent (P := P) hU_comp hU_ne hD_meas hDesign hC_cont hC_strict
      hL_meas hq ε I
  rw [Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm (fun _ : Fin N ↦ P) p hE_meas]
  have hcard : Fintype.card {i : Fin N // p i} = N - m := by
    have hsub := Fintype.card_subtype_compl (fun i : Fin N ↦ i ∈ I)
    simp only [Fintype.card_fin, Fintype.card_coe, hI] at hsub
    exact hsub
  have hfiber : ∀ z : {i : Fin N // ¬ p i} → D_t,
      Measure.pi (fun _ : {i : Fin N // p i} ↦ P)
        {y | e.symm (y, z) ∈ badSubEvent P hU_comp hU_ne hDesign hC_cont ε I} ≤
      ENNReal.ofReal ((1 - ε) ^ (N - m)) := by
    intro z
    let ω₀ : Fin N → D_t := e.symm (fun _ ↦ d₀, z)
    let u₀ : U := regMinSel hU_comp hU_ne hDesign hC_cont I ω₀
    have hsel_eq : ∀ y : {i : Fin N // p i} → D_t,
        regMinSel hU_comp hU_ne hDesign hC_cont I (e.symm (y, z)) = u₀ := by
      intro y
      refine regMinSel_eq_of_eqOn hU_comp hU_ne hDesign hC_cont hC_strict I fun i hi ↦ ?_
      have hnp : ¬ p i := not_not.mpr hi
      change (Equiv.piEquivPiSubtypeProd p (fun _ : Fin N ↦ D_t)).symm (y, z) i =
        (Equiv.piEquivPiSubtypeProd p (fun _ : Fin N ↦ D_t)).symm (fun _ ↦ d₀, z) i
      simp [Equiv.piEquivPiSubtypeProd, hnp]
    by_cases hviol : ε ≤ violationProb P D L u₀.1
    · have hsub : {y : {i : Fin N // p i} → D_t |
            e.symm (y, z) ∈ badSubEvent P hU_comp hU_ne hDesign hC_cont ε I} ⊆
          Set.univ.pi (fun _ : {i : Fin N // p i} ↦ {d : D_t | regLoss D L u₀ d ≤ 0}) := by
        intro y hy j _
        have hle := hy.2.1 j.1
        rw [hsel_eq y] at hle
        have hyj : e.symm (y, z) j.1 = y j := by
          change (Equiv.piEquivPiSubtypeProd p (fun _ : Fin N ↦ D_t)).symm (y, z) j.1 = y j
          simp [Equiv.piEquivPiSubtypeProd, j.2]
        rwa [hyj] at hle
      have hP_le : P {d : D_t | regLoss D L u₀ d ≤ 0} ≤ ENNReal.ofReal (1 - ε) := by
        have hmeas_gt : MeasurableSet {d : D_t | 0 < regLoss D L u₀ d} :=
          measurableSet_lt measurable_const (measurable_regLoss_right hD_meas hL_meas u₀)
        have hcompl : {d : D_t | regLoss D L u₀ d ≤ 0} = {d : D_t | 0 < regLoss D L u₀ d}ᶜ := by
          ext d
          simp
        rw [hcompl, prob_compl_eq_one_sub hmeas_gt]
        have hgt_ge : ENNReal.ofReal ε ≤ P {d : D_t | 0 < regLoss D L u₀ d} := by
          have hVeq : P {d : D_t | 0 < regLoss D L u₀ d} =
              ENNReal.ofReal (violationProb P D L u₀.1) := by
            rw [violationProb_eq_regLoss, Measure.real,
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
          rw [hVeq]
          exact ENNReal.ofReal_le_ofReal hviol
        calc
          1 - P {d : D_t | 0 < regLoss D L u₀ d} ≤ 1 - ENNReal.ofReal ε :=
            tsub_le_tsub_left hgt_ge 1
          _ = ENNReal.ofReal (1 - ε) := by
            rw [ENNReal.ofReal_sub 1 hε.1.le, ENNReal.ofReal_one]
      calc
        Measure.pi (fun _ : {i : Fin N // p i} ↦ P)
            {y | e.symm (y, z) ∈ badSubEvent P hU_comp hU_ne hDesign hC_cont ε I}
          ≤ Measure.pi (fun _ : {i : Fin N // p i} ↦ P)
              (Set.univ.pi fun _ : {i : Fin N // p i} ↦ {d : D_t | regLoss D L u₀ d ≤ 0}) :=
            measure_mono hsub
        _ = ∏ _ : {i : Fin N // p i}, P {d : D_t | regLoss D L u₀ d ≤ 0} := by
            rw [Measure.pi_pi]
        _ = (P {d : D_t | regLoss D L u₀ d ≤ 0}) ^ (N - m) := by
            rw [Finset.prod_const, Finset.card_univ, hcard]
        _ ≤ (ENNReal.ofReal (1 - ε)) ^ (N - m) := pow_le_pow_left' hP_le (N - m)
        _ = ENNReal.ofReal ((1 - ε) ^ (N - m)) := by
            rw [ENNReal.ofReal_pow (sub_nonneg.mpr hε.2.le)]
    · have hemp : {y : {i : Fin N // p i} → D_t |
          e.symm (y, z) ∈ badSubEvent P hU_comp hU_ne hDesign hC_cont ε I} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy
        exact hviol (by simpa [hsel_eq y] using hy.2.2)
      rw [hemp, measure_empty]
      exact bot_le
  calc
    ∫⁻ z, Measure.pi (fun _ : {i : Fin N // p i} ↦ P)
        {y | e.symm (y, z) ∈ badSubEvent P hU_comp hU_ne hDesign hC_cont ε I}
        ∂Measure.pi (fun _ : {i : Fin N // ¬ p i} ↦ P)
      ≤ ∫⁻ _, ENNReal.ofReal ((1 - ε) ^ (N - m))
          ∂Measure.pi (fun _ : {i : Fin N // ¬ p i} ↦ P) :=
        lintegral_mono hfiber
    _ = ENNReal.ofReal ((1 - ε) ^ (N - m)) := by
        rw [lintegral_const, measure_univ, mul_one]

private lemma exists_measurable_badSuperset {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t] [FiniteDimensional ℝ U_t]
    [MeasurableSpace D_t] {P : Measure D_t} [IsProbabilityMeasure P]
    {U : Set U_t} {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ}
    {ε β : ℝ}
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β (Module.finrank ℝ U_t) ≤ (N : ℝ)) :
    ∃ B : Set (Fin N → D_t),
      MeasurableSet B ∧
      (Measure.pi fun _ : Fin N ↦ P).real B ≤ β ∧
      {ω : Fin N → D_t | ∃ u, IsScenarioOptimal U C L ω u ∧ ε ≤ violationProb P D L u} ⊆ B ∧
      Bᶜ ⊆ {ω : Fin N → D_t | (∀ i : Fin N, ω i ∈ D) ∧
        (scenarioFeasibleSet U L ω = ∅ ∨
          ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε)} := by
  classical
  have hD := (isConvexControlDesign_iff U D C L).mp hDesign
  let _ : MeasurableSpace U_t := borel U_t
  have _ : BorelSpace U_t := ⟨rfl⟩
  have _ : Nonempty U := hU_ne.to_subtype
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq U
  set m : ℕ := Module.finrank ℝ U_t
  have hmN : m ≤ N := (finrank_lt_of_sampleComplexityBoundRepaired hε hβ hN).le
  let NullOut : Set (Fin N → D_t) := ⋃ i : Fin N, (fun ω : Fin N → D_t ↦ ω i) ⁻¹' Dᶜ
  let SubFam : Finset (Finset (Fin N)) := Finset.powersetCard m Finset.univ
  let B : Set (Fin N → D_t) :=
    NullOut ∪ ⋃ I ∈ SubFam, badSubEvent P hU_comp hU_ne hDesign hC_cont ε I
  have hNull_meas : MeasurableSet NullOut :=
    MeasurableSet.iUnion fun i ↦ hD_meas.compl.preimage (measurable_pi_apply i)
  have hNull_zero : Measure.pi (fun _ : Fin N ↦ P) NullOut = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have hpre : (fun ω : Fin N → D_t ↦ ω i) ⁻¹' Dᶜ =
        Set.univ.pi (Function.update (fun _ : Fin N ↦ Set.univ) i Dᶜ) := by
      ext ω
      simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
      constructor
      · intro h j
        by_cases hj : j = i
        · subst hj
          simpa using h
        · simp [hj]
      · intro h
        simpa using h i
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hPDc])
  have hB_meas : MeasurableSet B :=
    hNull_meas.union (Finset.measurableSet_biUnion SubFam fun I _ ↦
      measurableSet_badSubEvent (P := P) hU_comp hU_ne hD_meas hDesign hC_cont hC_strict
        hL_meas hq ε I)
  have hB_le : (Measure.pi fun _ : Fin N ↦ P).real B ≤ β := by
    have hmu_le : Measure.pi (fun _ : Fin N ↦ P) B ≤ ENNReal.ofReal β := by
      calc
        Measure.pi (fun _ : Fin N ↦ P) B
          ≤ Measure.pi (fun _ : Fin N ↦ P) NullOut +
              Measure.pi (fun _ : Fin N ↦ P)
                (⋃ I ∈ SubFam, badSubEvent P hU_comp hU_ne hDesign hC_cont ε I) :=
            measure_union_le _ _
        _ = Measure.pi (fun _ : Fin N ↦ P)
              (⋃ I ∈ SubFam, badSubEvent P hU_comp hU_ne hDesign hC_cont ε I) := by
            rw [hNull_zero, zero_add]
        _ ≤ ∑ I ∈ SubFam, Measure.pi (fun _ : Fin N ↦ P)
              (badSubEvent P hU_comp hU_ne hDesign hC_cont ε I) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _I ∈ SubFam, ENNReal.ofReal ((1 - ε) ^ (N - m)) := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            exact measure_badSubEvent_le hU_comp hU_ne hD_meas hPDc hDesign hC_cont hC_strict
              hL_meas hq hε (Finset.mem_powersetCard.mp hI).2
        _ = (Nat.choose N m : ℝ≥0∞) * ENNReal.ofReal ((1 - ε) ^ (N - m)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin]
        _ = ENNReal.ofReal ((Nat.choose N m : ℝ) * (1 - ε) ^ (N - m)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal β :=
            ENNReal.ofReal_le_ofReal (choose_mul_one_sub_pow_le_of_bound hε hβ hN)
    rw [Measure.real]
    exact (ENNReal.toReal_le_of_le_ofReal hβ.1.le hmu_le)
  have hbad_sub : ∀ ω : Fin N → D_t, (∀ i : Fin N, ω i ∈ D) →
      (∃ u, IsScenarioOptimal U C L ω u ∧ ε ≤ violationProb P D L u) →
      ω ∈ ⋃ I ∈ SubFam, badSubEvent P hU_comp hU_ne hDesign hC_cont ε I := by
    rintro ω hωD ⟨u, hu_opt, hviol⟩
    rw [isScenarioOptimal_iff] at hu_opt
    rcases hu_opt with ⟨hu_feas, hu_min⟩
    let f : Fin N → Set U_t := fun i ↦ {v ∈ U | L v (ω i) ≤ 0}
    have hf_conv : ∀ i : Fin N, Convex ℝ (f i) := fun i ↦
      (hD.2.2.2 (ω i) (hωD i)).2.convex_le 0
    have hF_eq : U ∩ ⋂ i : Fin N, f i = scenarioFeasibleSet U L ω := by
      ext v
      simp only [f, mem_scenarioFeasibleSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨fun ⟨hvU, h⟩ ↦ ⟨hvU, fun i ↦ (h i).2⟩,
        fun ⟨hvU, h⟩ ↦ ⟨hvU, fun i ↦ ⟨hvU, h i⟩⟩⟩
    have hu_mem' : u ∈ U ∩ ⋂ i : Fin N, f i := hF_eq.symm ▸ hu_feas
    have hu_min' : IsMinOn C (U ∩ ⋂ i : Fin N, f i) u := hF_eq.symm ▸ hu_min
    obtain ⟨I, hIcard, hu_I, hmin_I⟩ :=
      exists_card_eq_finset_opt hD.1 hD.2.2.1 hf_conv hu_mem' hu_min' hmN
    have hI_mem : I ∈ SubFam :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩
    refine mem_biUnion hI_mem ?_
    have huU : u ∈ U := (mem_scenarioFeasibleSet_iff U L ω u).mp hu_feas |>.1
    have hreg_u : (⟨u, huU⟩ : U) ∈ regFeas U D L I ω := fun i hi ↦ by
      rw [regLoss_of_mem ⟨u, huU⟩ (hωD i)]
      exact ((mem_iInter₂.mp hu_I.2 i hi)).2
    have hreg_min : IsMinOn (fun v : U ↦ C v.1) (regFeas U D L I ω) ⟨u, huU⟩ := fun v hv ↦ by
      refine hmin_I ⟨v.2, mem_iInter₂.mpr fun i hi ↦ ⟨v.2, ?_⟩⟩
      have hv_i := hv i hi
      rwa [regLoss_of_mem v (hωD i)] at hv_i
    have hsel_eq : regMinSel hU_comp hU_ne hDesign hC_cont I ω = ⟨u, huU⟩ :=
      regMinSel_unique hU_comp hU_ne hDesign hC_cont hC_strict I hreg_u hreg_min
    refine ⟨⟨⟨u, huU⟩, hreg_u⟩, fun j ↦ ?_, ?_⟩
    · rw [hsel_eq, regLoss_of_mem ⟨u, huU⟩ (hωD j)]
      exact ((mem_scenarioFeasibleSet_iff U L ω u).mp hu_feas).2 j
    · simpa [hsel_eq] using hviol
  refine ⟨B, hB_meas, hB_le, ?_, ?_⟩
  · intro ω hω
    by_cases hωD : ∀ i : Fin N, ω i ∈ D
    · exact Or.inr (hbad_sub ω hωD hω)
    · push Not at hωD
      rcases hωD with ⟨i, hi⟩
      exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
  · intro ω hω_notB
    have hωD : ∀ i : Fin N, ω i ∈ D := fun i ↦ by
      by_contra hi
      exact hω_notB (Or.inl (mem_iUnion.mpr ⟨i, hi⟩))
    refine ⟨hωD, ?_⟩
    rcases (scenarioFeasibleSet U L ω).eq_empty_or_nonempty with hemp | hne
    · exact Or.inl hemp
    · right
      have hcomp : IsCompact (scenarioFeasibleSet U L ω) :=
        isCompact_scenarioFeasibleSet hU_comp fun i ↦ (hD.2.2.2 (ω i) (hωD i)).1
      have hsubU : scenarioFeasibleSet U L ω ⊆ U :=
        fun v hv ↦ ((mem_scenarioFeasibleSet_iff U L ω v).mp hv).1
      obtain ⟨u, hu_feas, hu_min⟩ := hcomp.exists_isMinOn hne (hC_cont.mono hsubU)
      have hu_opt : IsScenarioOptimal U C L ω u :=
        (isScenarioOptimal_iff U C L ω u).mpr ⟨hu_feas, hu_min⟩
      refine ⟨u, hu_opt, ?_⟩
      by_contra hge
      have hge' : ε ≤ violationProb P D L u := not_lt.mp hge
      exact hω_notB (Or.inr (hbad_sub ω hωD ⟨u, hu_opt, hge'⟩))

end MeasurabilityAndConditioning

/-! ### 4. Headline Repaired Calafiore–Campi Theorems -/

section HeadlineTheorems

/-- **Repaired Theorem `\ref{thm:num_sample}` (`Draft-Safe-RL-Scenario.tex:457–463`, failure-event
form)**: under convexity (`IsConvexControlDesign`), compactness of `U`, continuity and strict
convexity of `C` on `U`, measurability of `L u ·`, and
`N ≥ sampleComplexityBoundRepaired ε β (Module.finrank ℝ U_t)`, the product probability that the
scenario optimum violates the chance constraint with probability at least `ε` is at most `β`. -/
theorem thm_num_sample_repaired {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t] [FiniteDimensional ℝ U_t]
    [MeasurableSpace D_t] {P : Measure D_t} [IsProbabilityMeasure P]
    {U : Set U_t} {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ} {ε β : ℝ}
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0)
    (hU_comp : IsCompact U) (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β (Module.finrank ℝ U_t) ≤ (N : ℝ)) :
    (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → D_t | ∃ u, IsScenarioOptimal U C L ω u ∧ ε ≤ violationProb P D L u} ≤ β := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · have hemp : {ω : Fin N → D_t |
        ∃ u, IsScenarioOptimal ∅ C L ω u ∧ ε ≤ violationProb P D L u} = ∅ := by
      ext ω
      simp [isScenarioOptimal_iff, mem_scenarioFeasibleSet_iff]
    rw [hemp, measureReal_empty]
    exact hβ.1.le
  · obtain ⟨B, _, hB_le, hsub, _⟩ :=
      exists_measurable_badSuperset (P := P) hD_meas hPDc hU_comp hU_ne hDesign hC_cont hC_strict
        hL_meas hε hβ hN
    exact (measureReal_mono hsub).trans hB_le

/-- **Repaired Theorem `\ref{thm:num_sample}` (good-event form allowing infeasibility)**: under
the hypotheses of `thm_num_sample_repaired`, with product probability at least `1 - β`, either
`RCP^t_N` is infeasible or its optimal solution `uStar` satisfies
`violationProb P D L uStar < ε`. -/
theorem thm_num_sample_good_event_repaired {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t] [FiniteDimensional ℝ U_t]
    [MeasurableSpace D_t] {P : Measure D_t} [IsProbabilityMeasure P]
    {U : Set U_t} {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ} {ε β : ℝ}
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0)
    (hU_comp : IsCompact U) (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β (Module.finrank ℝ U_t) ≤ (N : ℝ)) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → D_t | scenarioFeasibleSet U L ω = ∅ ∨
        ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · have huniv : {ω : Fin N → D_t | scenarioFeasibleSet ∅ L ω = ∅ ∨
        ∃ u, IsScenarioOptimal ∅ C L ω u ∧ violationProb P D L u < ε} = Set.univ := by
      ext ω
      simp [scenarioFeasibleSet_def]
    rw [huniv, probReal_univ]
    linarith [hβ.1]
  · obtain ⟨B, hB_meas, hB_le, _, hcompl_sub⟩ :=
      exists_measurable_badSuperset (P := P) hD_meas hPDc hU_comp hU_ne hDesign hC_cont hC_strict
        hL_meas hε hβ hN
    have hcompl_eq : (Measure.pi fun _ : Fin N ↦ P).real Bᶜ =
        1 - (Measure.pi fun _ : Fin N ↦ P).real B := by
      have hsum := measureReal_add_measureReal_compl (μ := Measure.pi fun _ : Fin N ↦ P) hB_meas
      rw [probReal_univ] at hsum
      linarith
    have hsub : Bᶜ ⊆ {ω : Fin N → D_t | scenarioFeasibleSet U L ω = ∅ ∨
        ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} :=
      fun ω hω ↦ (hcompl_sub hω).2
    calc
      1 - β ≤ 1 - (Measure.pi fun _ : Fin N ↦ P).real B := by linarith
      _ = (Measure.pi fun _ : Fin N ↦ P).real Bᶜ := hcompl_eq.symm
      _ ≤ (Measure.pi fun _ : Fin N ↦ P).real
            {ω : Fin N → D_t | scenarioFeasibleSet U L ω = ∅ ∨
              ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} :=
          measureReal_mono hsub

/-- **Repaired Theorem `\ref{thm:num_sample}` (feasible-program form)**: adding feasibility on
every sample tuple in `D^N`, with product probability at least `1 - β`, `RCP^t_N` has an optimal
solution `uStar` satisfying `violationProb P D L uStar < ε`. -/
theorem thm_num_sample_repaired_of_feasible {U_t D_t : Type*} {N : ℕ}
    [NormedAddCommGroup U_t] [NormedSpace ℝ U_t] [FiniteDimensional ℝ U_t]
    [MeasurableSpace D_t] {P : Measure D_t} [IsProbabilityMeasure P]
    {U : Set U_t} {D : Set D_t} {C : U_t → ℝ} {L : U_t → D_t → ℝ} {ε β : ℝ}
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0)
    (hU_comp : IsCompact U) (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β (Module.finrank ℝ U_t) ≤ (N : ℝ))
    (hfeas : ∀ ω : Fin N → D_t, (∀ i : Fin N, ω i ∈ D) → (scenarioFeasibleSet U L ω).Nonempty) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → D_t | ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} := by
  have hD_ne : D.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hPDc
  obtain ⟨d₀, hd₀⟩ := hD_ne
  obtain ⟨u₀, hu₀⟩ := hfeas (fun _ ↦ d₀) (fun _ ↦ hd₀)
  have hU_ne : U.Nonempty := ⟨u₀, ((mem_scenarioFeasibleSet_iff U L (fun _ ↦ d₀) u₀).mp hu₀).1⟩
  obtain ⟨B, hB_meas, hB_le, _, hcompl_sub⟩ :=
    exists_measurable_badSuperset (P := P) hD_meas hPDc hU_comp hU_ne hDesign hC_cont hC_strict
      hL_meas hε hβ hN
  have hcompl_eq : (Measure.pi fun _ : Fin N ↦ P).real Bᶜ =
      1 - (Measure.pi fun _ : Fin N ↦ P).real B := by
    have hsum := measureReal_add_measureReal_compl (μ := Measure.pi fun _ : Fin N ↦ P) hB_meas
    rw [probReal_univ] at hsum
    linarith
  have hsub : Bᶜ ⊆ {ω : Fin N → D_t |
      ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} := by
    intro ω hω
    rcases hcompl_sub hω with ⟨hωD, hemp | hgood⟩
    · exact ((hfeas ω hωD).ne_empty hemp).elim
    · exact hgood
  calc
    1 - β ≤ 1 - (Measure.pi fun _ : Fin N ↦ P).real B := by linarith
    _ = (Measure.pi fun _ : Fin N ↦ P).real Bᶜ := hcompl_eq.symm
    _ ≤ (Measure.pi fun _ : Fin N ↦ P).real
          {ω : Fin N → D_t | ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} :=
        measureReal_mono hsub

/-- Specialization of `thm_num_sample_repaired` to `EuclideanSpace ℝ (Fin m)` via
`finrank_euclideanSpace_fin`. -/
theorem thm_num_sample_repaired_euclidean {m N : ℕ} {D_t : Type*}
    [MeasurableSpace D_t] {P : Measure D_t} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} {D : Set D_t}
    {C : EuclideanSpace ℝ (Fin m) → ℝ} {L : EuclideanSpace ℝ (Fin m) → D_t → ℝ}
    {ε β : ℝ}
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0)
    (hU_comp : IsCompact U) (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β m ≤ (N : ℝ)) :
    (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → D_t | ∃ u, IsScenarioOptimal U C L ω u ∧ ε ≤ violationProb P D L u} ≤ β :=
  thm_num_sample_repaired hD_meas hPDc hU_comp hDesign hC_cont hC_strict hL_meas hε hβ
    (by simpa [finrank_euclideanSpace_fin] using hN)

/-- Specialization of `thm_num_sample_repaired_of_feasible` to `EuclideanSpace ℝ (Fin m)` via
`finrank_euclideanSpace_fin`. -/
theorem thm_num_sample_repaired_of_feasible_euclidean {m N : ℕ} {D_t : Type*}
    [MeasurableSpace D_t] {P : Measure D_t} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} {D : Set D_t}
    {C : EuclideanSpace ℝ (Fin m) → ℝ} {L : EuclideanSpace ℝ (Fin m) → D_t → ℝ}
    {ε β : ℝ}
    (hD_meas : MeasurableSet D) (hPDc : P Dᶜ = 0)
    (hU_comp : IsCompact U) (hDesign : IsConvexControlDesign U D C L)
    (hC_cont : ContinuousOn C U) (hC_strict : StrictConvexOn ℝ U C)
    (hL_meas : ∀ u ∈ U, Measurable (fun d ↦ L u d))
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hN : sampleComplexityBoundRepaired ε β m ≤ (N : ℝ))
    (hfeas : ∀ ω : Fin N → D_t, (∀ i : Fin N, ω i ∈ D) → (scenarioFeasibleSet U L ω).Nonempty) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → D_t | ∃ u, IsScenarioOptimal U C L ω u ∧ violationProb P D L u < ε} :=
  thm_num_sample_repaired_of_feasible hD_meas hPDc hU_comp hDesign hC_cont hC_strict hL_meas
    hε hβ (by simpa [finrank_euclideanSpace_fin] using hN) hfeas

end HeadlineTheorems

end Papers.arxiv_2309_10251
