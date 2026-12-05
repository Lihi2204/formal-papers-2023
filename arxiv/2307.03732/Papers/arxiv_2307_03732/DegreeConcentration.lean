module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.AuxiliaryFunctions
public import Papers.arxiv_2307_03732.ModelTransitions

import PaperLib.Probability.Martingale.Concentration
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.ConditionalProbability
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Subset-Degree Exponential Supermartingales and Vertex Degree Concentration

Formalizes `paShiftFiltration` and subset/vertex degree concentration (`arXiv:2307.03732v1`):
- `measureReal_exists_subsetGraphDeg_le_of_ge` & `measureReal_exists_sum_vertexDegree_lt`;
- `degree_lower_bound` (Lemma 6.1, [AR22] Theorem 1, `\label{thm:deglowerbound}`);
- `measureReal_exists_vertexDegree_ge_inter_arrival` & `cond_exists_vertexDegree_ge_arrival`
  ([ARV23] Lemma 5, `\label{e:valesin_deg_upperbound}`).
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Topology

/-! ### 1. Shifted Prefix Filtration and One-Step Increment Estimates -/

/-- Shifted prefix filtration `k ↦ paFiltration (n + k)` starting at step `n`. -/
def paShiftFiltration (n : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace PASample) where
  seq k := paFiltration (n + k)
  mono' _ _ h := paFiltration.mono (Nat.add_le_add_left h n)
  le' k := paFiltration.le (n + k)

/-- Definitional unfolding of `paShiftFiltration`. -/
@[simp] theorem paShiftFiltration_apply (n k : ℕ) :
    paShiftFiltration n k = paFiltration (n + k) := by rfl

private abbrev PhiTailBound (f : ℝ → ℝ) (C_f : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Summable (fun s : ℕ ↦ if m ≤ s then 1 / ((s : ℝ) * paPhi f (s + 1)) else 0)
    ∧ (∑' s : ℕ, if m ≤ s then 1 / ((s : ℝ) * paPhi f (s + 1)) else 0) ≤ C_f / paPhi f m

private lemma int_bdd {g : PASample → ℝ} (hg : Measurable g) {C : ℝ}
    (hb : ∀ ω, 0 ≤ g ω ∧ g ω ≤ C) : Integrable g paMeasure :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hb ω).1]; exact (hb ω).2)

private lemma m_nat {m : MeasurableSpace PASample} {g : PASample → ℕ} (hg : Measurable[m] g) :
    Measurable[m] fun ω ↦ (g ω : ℝ) := measurable_from_top.comp hg

private lemma m_vdeg_filt (f : ℝ → ℝ) (s i : ℕ) :
    Measurable[paFiltration s] fun ω ↦ (vertexDegree f s i ω : ℝ) :=
  m_nat (measurable_vertexDegree_paFiltration f s i)

private lemma m_vdeg (f : ℝ → ℝ) (s i : ℕ) :
    Measurable fun ω ↦ (vertexDegree f s i ω : ℝ) :=
  (m_vdeg_filt f s i).mono (paFiltration.le s) le_rfl

private lemma int_vdeg (f : ℝ → ℝ) (s i : ℕ) :
    Integrable (fun ω ↦ (vertexDegree f s i ω : ℝ)) paMeasure :=
  int_bdd (m_vdeg f s i) (C := ((2 * max 1 s : ℕ) : ℝ))
    fun ω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (vertexDegree_le_two_mul_max f s i ω)⟩

private lemma phi_mono {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    paPhi f a ≤ paPhi f b :=
  (eq_or_lt_of_le hab).elim (· ▸ le_rfl) fun h ↦
    (hf.strictMonoOn_paPhi (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans hab)) h).le

private lemma recip_nn {f : ℝ → ℝ} (hf : IsEdgeStepFun f) (r : ℕ) :
    0 ≤ 1 / ((r : ℝ) * paPhi f (r + 1)) := by have := (hf.paPhi_pos (r + 1)).le; positivity

private lemma vc_eq_arr {f : ℝ → ℝ} {i n : ℕ} (hn : 1 ≤ n) {ω : PASample}
    (harr : arrivalTimeNat f i ω = n) : vertexCount f n ω = i := by
  have hne : {t : ℕ | 1 ≤ t ∧ vertexCount f t ω = i}.Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    rw [arrivalTimeNat_def, hem, Nat.sInf_empty] at harr; omega
  exact harr ▸ (Nat.sInf_mem hne).2

private lemma sum_Ico_recip_le {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {C_f : ℝ}
    (hsum : PhiTailBound f C_f) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ r ∈ Finset.Ico n (n + k), 1 / ((r : ℝ) * paPhi f (r + 1)) ≤ C_f / paPhi f n := by
  obtain ⟨hs, ht⟩ := hsum n hn; let g r := if n ≤ r then 1 / ((r : ℝ) * paPhi f (r + 1)) else 0
  calc ∑ r ∈ Finset.Ico n (n + k), 1 / ((r : ℝ) * paPhi f (r + 1))
      = ∑ r ∈ Finset.Ico n (n + k), g r := Finset.sum_congr rfl fun r hr ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hr).1 h).symm
    _ ≤ ∑' s : ℕ, g s := hs.sum_le_tsum _ fun s _ ↦ by
          dsimp only [g]; split_ifs; exacts [recip_nn hf s, le_rfl]
    _ ≤ C_f / paPhi f n := ht

private lemma ville_exp_bound {Z : ℕ → PASample → ℝ} {F : Filtration ℕ inferInstance}
    (hZ : Supermartingale Z F paMeasure) (hZ_nn : ∀ k ω, 0 ≤ Z k ω) {E S : Set PASample}
    (hE : MeasurableSet E) (l bd : ℝ) {rhs : ℝ} (hl : 0 < l)
    (hsub : S ⊆ {ω | ∃ k, l ≤ Z k ω}) (hpt : ∀ ω, Z 0 ω ≤ E.indicator (fun _ ↦ bd) ω)
    (hrhs : bd * paMeasure.real E / l ≤ rhs) : paMeasure.real S ≤ rhs :=
  (measureReal_mono hsub).trans <| (hZ.measureReal_exists_ge_le (fun k ↦ .of_forall (hZ_nn k))
    hl).trans <| (div_le_div_of_nonneg_right ((integral_mono (hZ.integrable 0)
    ((integrable_const bd).indicator hE) hpt).trans_eq <| by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]) hl.le).trans hrhs

private lemma ae_ce_mono_quad {s : ℕ} (c₁ c₂ : ℝ) {G g₁ g₂ : PASample → ℝ}
    (hG : Integrable G paMeasure) (hg₁ : Integrable g₁ paMeasure) (hg₂ : Integrable g₂ paMeasure)
    (hpt : ∀ ω, G ω ≤ 1 + c₁ * g₁ ω + c₂ * g₂ ω) : paMeasure[G | paFiltration s] ≤ᵐ[paMeasure]
      fun ω ↦ 1 + c₁ * paMeasure[g₁ | paFiltration s] ω +
        c₂ * paMeasure[g₂ | paFiltration s] ω := by
  have hc := condExp_const (μ := paMeasure) (paFiltration.le s) (1 : ℝ)
  have h1s : Integrable ((fun _ : PASample ↦ (1 : ℝ)) + c₁ • g₁) paMeasure :=
    (integrable_const (1 : ℝ)).add (hg₁.smul c₁)
  refine (condExp_mono hG (h1s.add (hg₂.smul c₂)) (.of_forall hpt)).trans ?_
  filter_upwards [condExp_add h1s (hg₂.smul c₂) (paFiltration s),
    condExp_add (integrable_const (1 : ℝ)) (hg₁.smul c₁) (paFiltration s),
    condExp_smul c₁ g₁ (paFiltration s), condExp_smul c₂ g₂ (paFiltration s)]
    with ω h1 h2 hs1 hs2
  change paMeasure[((fun _ ↦ (1 : ℝ)) + c₁ • g₁) + c₂ • g₂ | paFiltration s] ω = _ at h1
  change paMeasure[(fun _ ↦ (1 : ℝ)) + c₁ • g₁ | paFiltration s] ω = _ at h2
  change paMeasure[c₁ • g₁ | paFiltration s] ω = _ at hs1
  change paMeasure[c₂ • g₂ | paFiltration s] ω = _ at hs2
  rw [h1]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 hs1 hs2 ⊢
  rw [h2, hc, hs1, hs2]

private lemma ae_ind_ce_sub {s : ℕ} {A : Set PASample} (hA : MeasurableSet[paFiltration s] A)
    {f₁ f₀ rhs : PASample → ℝ} (hf₁ : Integrable f₁ paMeasure) (hf₀ : Integrable f₀ paMeasure)
    (hf₀_sm : StronglyMeasurable[paFiltration s] f₀)
    (hce : paMeasure[A.indicator f₁ | paFiltration s] =ᵐ[paMeasure] A.indicator rhs) :
    A.indicator (paMeasure[fun ω ↦ f₁ ω - f₀ ω | paFiltration s]) =ᵐ[paMeasure]
      A.indicator fun ω ↦ rhs ω - f₀ ω := by
  have hAt := paFiltration.le s _ hA
  have hce₀ := condExp_of_stronglyMeasurable (paFiltration.le s) (hf₀_sm.indicator hA)
    (hf₀.indicator hAt)
  have hsub : A.indicator (f₁ - f₀) = A.indicator f₁ - A.indicator f₀ := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  filter_upwards [condExp_indicator (hf₁.sub hf₀) hA,
    condExp_sub (hf₁.indicator hAt) (hf₀.indicator hAt) (paFiltration s), hce] with ω h1 h2 h3
  change paMeasure[A.indicator (f₁ - f₀) | paFiltration s] ω = _ at h1
  change paMeasure[A.indicator f₁ - A.indicator f₀ | paFiltration s] ω = _ at h2
  change A.indicator (paMeasure[f₁ - f₀ | paFiltration s]) ω = A.indicator (fun ω ↦ rhs ω - f₀ ω) ω
  rw [← h1, hsub, h2]; simp only [Pi.sub_apply] at h2 ⊢; rw [h3, hce₀]
  by_cases hω : ω ∈ A <;> simp [hω]

private lemma ae_ce_ind_sub_eq_zero {s : ℕ} {A : Set PASample}
    (hA : MeasurableSet[paFiltration s] A) {f₁ f₀ : PASample → ℝ} (hf₁ : Integrable f₁ paMeasure)
    (hf₀ : Integrable f₀ paMeasure) (hf₀_sm : StronglyMeasurable[paFiltration s] f₀)
    (hce : A.indicator (paMeasure[f₁ | paFiltration s]) =ᵐ[paMeasure] A.indicator f₀) :
    paMeasure[A.indicator fun ω ↦ f₁ ω - f₀ ω | paFiltration s] =ᵐ[paMeasure] 0 := by
  filter_upwards [condExp_indicator (hf₁.sub hf₀) hA,
    ae_ind_ce_sub hA hf₁ hf₀ hf₀_sm ((condExp_indicator hf₁ hA).trans hce)] with ω h1 h2
  change paMeasure[A.indicator (f₁ - f₀) | paFiltration s] ω = _ at h1
  change A.indicator (paMeasure[f₁ - f₀ | paFiltration s]) ω = _ at h2
  change paMeasure[A.indicator (f₁ - f₀) | paFiltration s] ω = 0
  rw [h1, h2]; by_cases hω : ω ∈ A <;> simp [hω]

private lemma paFiltration_finset_mem {m : MeasurableSpace PASample} {B : PASample → Finset ℕ}
    (hB : Measurable[m] B) (v : ℕ) : MeasurableSet[m] {ω | v ∈ B ω} := by
  let : MeasurableSpace PASample := m
  exact measurableSet_setOfPred.2 ((measurable_finset_mem v).comp hB)

private lemma m_subsetGraphDeg (f : ℝ → ℝ) (s : ℕ) {B : PASample → Finset ℕ}
    (hB : Measurable[paFiltration s] B) :
    Measurable[paFiltration s] fun ω ↦ subsetGraphDeg (paGraph f s ω) (B ω) := by
  classical
  have heq : (fun ω ↦ subsetGraphDeg (paGraph f s ω) (B ω)) = fun ω ↦
      ∑ v ∈ Finset.Icc 1 (max 1 s), if v ∈ B ω then (paGraph f s ω).degree v else 0 := by
    ext ω; rw [subsetGraphDeg_def, ← Finset.sum_filter, ← Finset.sum_subset
      Finset.inter_subset_left, show B ω ∩ Finset.Icc 1 (max 1 s) =
        (Finset.Icc 1 (max 1 s)).filter (· ∈ B ω) by ext v; simp [and_comm]]
    exact fun v hv hnv ↦ (paGraph f s ω).degree_eq_zero_of_notMem fun hmV ↦ hnv
      (Finset.mem_inter.mpr ⟨hv, Finset.mem_coe.mp (vertexSet_paGraph_subset_Icc f s ω hmV)⟩)
  rw [heq]; exact Finset.measurable_sum _ fun v _ ↦ Measurable.ite (paFiltration_finset_mem hB v)
    (@Measurable.comp PASample (Graph ℕ ℕ) ℕ (paFiltration s) instMeasurableSpaceGraph _
      (fun G ↦ G.degree v) (paGraph f s) (fun _ _ ↦ trivial)
      (measurable_paGraph_paFiltration f s)) measurable_const

private lemma subsetGraphDeg_succ_sub (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (B : Finset ℕ)
    (ω : PASample) : subsetGraphDeg (paGraph f s ω) B ≤ subsetGraphDeg (paGraph f (s + 1) ω) B ∧
      subsetGraphDeg (paGraph f (s + 1) ω) B - subsetGraphDeg (paGraph f s ω) B ≤ 2 := by
  have he : s + 1 ∉ E(paGraph f s ω) := by rw [edgeSet_paGraph, max_eq_right hs]; simp
  have hadd : ∀ a b, subsetGraphDeg (addLink (paGraph f s ω) (s + 1) a b) B =
      subsetGraphDeg (paGraph f s ω) B + (if a ∈ B then 1 else 0) +
        (if b ∈ B then 1 else 0) := fun a b ↦ by
    rw [subsetGraphDeg_def, subsetGraphDeg_def, Finset.sum_congr rfl fun v _ ↦
      degree_addLink (finite_edgeSet_paGraph f s ω) he a b v, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [paGraph_succ f hs ω]; dsimp only; split_ifs <;> rw [hadd] <;> split_ifs <;> omega

private lemma int_subsetGraphDeg (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) {B : PASample → Finset ℕ}
    (hB : Measurable[paFiltration s] B) :
    Integrable (fun ω ↦ (subsetGraphDeg (paGraph f s ω) (B ω) : ℝ)) paMeasure :=
  int_bdd ((m_nat (m_subsetGraphDeg f s hB)).mono (paFiltration.le s) le_rfl)
    (C := ((2 * s : ℕ) : ℝ)) fun ω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr <| by
      have heq : subsetGraphDeg (paGraph f s ω) (B ω) =
          subsetGraphDeg (paGraph f s ω) (B ω ∩ Finset.Icc 1 s) := by
        rw [subsetGraphDeg_def, subsetGraphDeg_def, ← Finset.sum_subset Finset.inter_subset_left]
        exact fun v hv hnv ↦ (paGraph f s ω).degree_eq_zero_of_notMem fun hmV ↦ by
          have hm := Finset.mem_coe.mp (vertexSet_paGraph_subset_Icc f s ω hmV)
          rw [max_eq_right hs] at hm; exact hnv (Finset.mem_inter.mpr ⟨hv, hm⟩)
      rw [heq, subsetGraphDeg_def]
      exact (Finset.sum_le_sum_of_subset Finset.inter_subset_right).trans_eq <| by
        have h := sum_degree_Icc_paGraph f s ω; rwa [max_eq_right hs] at h⟩

private noncomputable def stepSlope (f : ℝ → ℝ) (s : ℕ) : ℝ :=
  1 / (s : ℝ) - f (((s + 1 : ℕ) : ℝ)) / (2 * (s : ℝ))

private lemma stepSlope_bounds {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {s : ℕ} (hs : 1 ≤ s) :
    1 / (2 * (s : ℝ)) ≤ stepSlope f s ∧ stepSlope f s ≤ 1 / (s : ℝ) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hf_mem := hf (((s + 1 : ℕ) : ℝ)) (by positivity)
  rw [stepSlope]; refine ⟨?_, sub_le_self _ (div_nonneg hf_mem.1 (by positivity))⟩
  rw [show 1 / (s : ℝ) = 2 / (2 * (s : ℝ)) by field_simp [hs0.ne'], ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hf_mem.2]) (by positivity)

private lemma paPhi_succ_stepSlope (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) :
    paPhi f (s + 1) = paPhi f s * (1 + stepSlope f s) := by
  rw [paPhi_succ f hs, stepSlope]; push_cast; ring

private lemma ce_subsetGraphDeg_succ_fun {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {n s : ℕ}
    (hn : 1 ≤ n) (hns : n ≤ s) {E : Set PASample} (hE : MeasurableSet[paFiltration n] E)
    {B : PASample → Finset ℕ} (hB : Measurable[paFiltration n] B)
    (hB_sub : ∀ ω ∈ E, B ω ⊆ Finset.Icc 1 n) :
    paMeasure[E.indicator fun ω ↦ (subsetGraphDeg (paGraph f (s + 1) ω) (B ω) : ℝ) |
        paFiltration s] =ᵐ[paMeasure]
    E.indicator fun ω ↦ (1 + stepSlope f s) * (subsetGraphDeg (paGraph f s ω) (B ω) : ℝ) := by
  classical
  have hs : 1 ≤ s := hn.trans hns; let Bn ω := B ω ∩ Finset.Icc 1 n
  have hBn_m : Measurable[paFiltration n] Bn := by
    let : MeasurableSpace PASample := paFiltration n; exact hB.inter_finset measurable_const
  let P := (Finset.Icc 1 n).powerset; let E_B A := E ∩ {ω | Bn ω = A}
  have hm_EB : ∀ A ∈ P, MeasurableSet[paFiltration s] (E_B A) := fun A _ ↦
    paFiltration.mono hns _ (hE.inter ((show {ω | Bn ω = A} =
        (⋂ v ∈ A, {ω | v ∈ Bn ω}) ∩ (⋂ v ∈ Finset.Icc 1 n \ A, {ω | v ∉ Bn ω}) by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_sdiff]
      exact ⟨fun h ↦ ⟨fun v hv ↦ h ▸ hv, fun v hv ↦ h ▸ hv.2⟩, fun ⟨h₁, h₂⟩ ↦ Finset.ext fun v ↦
        ⟨fun hv ↦ by_contra fun hnv ↦ h₂ v ⟨(Finset.mem_inter.mp hv).2, hnv⟩ hv, h₁ v⟩⟩) ▸
      (Finset.measurableSet_biInter A fun v _ ↦ paFiltration_finset_mem hBn_m v).inter
        (Finset.measurableSet_biInter _ fun v _ ↦ (paFiltration_finset_mem hBn_m v).compl)))
  have hdec : ∀ (g : Finset ℕ → PASample → ℝ),
      (E.indicator fun ω ↦ g (B ω) ω) = ∑ A ∈ P, (E_B A).indicator (g A) := fun g ↦
    funext fun ω ↦ by
      rw [Finset.sum_apply]; by_cases hω : ω ∈ E
      · have hmem : Bn ω ∈ P := Finset.mem_powerset.mpr Finset.inter_subset_right
        rw [Set.indicator_of_mem hω, Finset.sum_congr rfl fun A _ ↦ (by
            by_cases hA : Bn ω = A <;> simp [E_B, hω, hA] :
            (E_B A).indicator (g A) ω = if Bn ω = A then g A ω else 0),
          Finset.sum_ite_eq P (Bn ω), ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
          show B ω = Bn ω from (Finset.inter_eq_left.mpr (hB_sub ω hω)).symm]
      · simp [E_B, hω]
  let D (t : ℕ) (A : Finset ℕ) (ω : PASample) : ℝ := (subsetGraphDeg (paGraph f t ω) A : ℝ)
  have hint_deg : ∀ A, Integrable (D (s + 1) A) paMeasure :=
    fun A ↦ int_subsetGraphDeg f (by omega) measurable_const
  have hterm : ∀ A ∈ P, paMeasure[(E_B A).indicator (D (s + 1) A) | paFiltration s] =ᵐ[paMeasure]
      (E_B A).indicator fun ω ↦ (1 + stepSlope f s) * D s A ω := fun A hA ↦ by
    filter_upwards [condExp_indicator (hint_deg A) (hm_EB A hA), condExp_subsetGraphDeg_succ hf hs
      ((Finset.mem_powerset.mp hA).trans (Finset.Icc_subset_Icc_right hns))] with ω h1 h2
    change _ = _ at h1; rw [h1]; by_cases hEA : ω ∈ E_B A
    · simp only [Set.indicator_of_mem hEA, D, h2, stepSlope]; push_cast; ring
    · simp [hEA]
  rw [hdec (D (s + 1)), hdec fun A ω ↦ (1 + stepSlope f s) * D s A ω]
  refine (condExp_finsetSum (fun A hA ↦ (hint_deg A).indicator
    ((paFiltration.le s) _ (hm_EB A hA))) (paFiltration s)).trans ?_
  filter_upwards [(ae_ball_iff P.countable_toSet).mpr hterm] with ω hω
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl hω

/-! ### 2. Exponential Supermartingale and General Subset-Degree Lower Tail -/

private noncomputable def subsetNorm (f : ℝ → ℝ) (n : ℕ) (B : PASample → Finset ℕ)
    (k : ℕ) (ω : PASample) : ℝ :=
  (subsetGraphDeg (paGraph f (n + k) ω) (B ω) : ℝ) / paPhi f (n + k)

private noncomputable def lowerTheta (f : ℝ → ℝ) (C_f : ℝ) (n k : ℕ) : ℝ :=
  (6 * C_f / paPhi f n - 2 * ∑ r ∈ Finset.Ico n (n + k), 1 / ((r : ℝ) * paPhi f (r + 1)))⁻¹

private lemma lowerTheta_step {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {C_f : ℝ} (hC : 0 < C_f)
    (hsum : PhiTailBound f C_f) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    0 < lowerTheta f C_f n k ∧ paPhi f n / (6 * C_f) ≤ lowerTheta f C_f n k ∧
      lowerTheta f C_f n k ≤ paPhi f n / (4 * C_f) ∧
      (lowerTheta f C_f n (k + 1)) ^ 2 / (((n + k : ℕ) : ℝ) * paPhi f (n + k + 1)) ≤
        lowerTheta f C_f n (k + 1) - lowerTheta f C_f n k := by
  have hpn := hf.paPhi_pos n
  let invT m := 6 * C_f / paPhi f n -
    2 * ∑ r ∈ Finset.Ico n (n + m), 1 / ((r : ℝ) * paPhi f (r + 1))
  have hinv : ∀ m, 4 * C_f / paPhi f n ≤ invT m ∧ invT m ≤ 6 * C_f / paPhi f n := fun m ↦ by
    have h1 := sum_Ico_recip_le hf hsum hn m
    have hnn : 0 ≤ ∑ r ∈ Finset.Ico n (n + m), 1 / ((r : ℝ) * paPhi f (r + 1)) :=
      Finset.sum_nonneg fun r _ ↦ recip_nn hf r
    constructor <;> linarith [mul_le_mul_of_nonneg_left h1 two_pos.le,
      show 2 * (C_f / paPhi f n) = 2 * C_f / paPhi f n by ring,
      show 6 * C_f / paPhi f n - 2 * C_f / paPhi f n = 4 * C_f / paPhi f n by ring]
  obtain ⟨hl₀, hu₀⟩ := hinv k; obtain ⟨hl₁, _⟩ := hinv (k + 1)
  have h0 : 0 < invT k := lt_of_lt_of_le (by positivity) hl₀
  have h1 : 0 < invT (k + 1) := lt_of_lt_of_le (by positivity) hl₁
  have hdiff : invT k - invT (k + 1) = 2 / (((n + k : ℕ) : ℝ) * paPhi f (n + k + 1)) := by
    simp only [invT, show n + (k + 1) = n + k + 1 by omega,
      Finset.sum_Ico_succ_top (Nat.le_add_right n k)]; ring
  have hratio : lowerTheta f C_f n (k + 1) ≤ 2 * lowerTheta f C_f n k := by
    rw [lowerTheta, lowerTheta, inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ h1 h0]
    linarith [hu₀, hl₁, show 6 * C_f / paPhi f n = 6 * (C_f / paPhi f n) by ring,
      show 4 * C_f / paPhi f n = 4 * (C_f / paPhi f n) by ring]
  refine ⟨inv_pos.mpr h0, ?_, ?_, ?_⟩
  · rw [lowerTheta, inv_eq_one_div, one_div, le_inv_comm₀ (by positivity) h0]; simpa using hu₀
  · rw [lowerTheta, inv_eq_one_div, one_div, inv_le_comm₀ h0 (by positivity)]; simpa using hl₀
  · have hnk_pos : (0 : ℝ) < (n + k : ℕ) := by exact_mod_cast (by omega : 0 < n + k)
    have hpk1 := hf.paPhi_pos (n + k + 1)
    have h_eq : lowerTheta f C_f n (k + 1) - lowerTheta f C_f n k =
        lowerTheta f C_f n k * lowerTheta f C_f n (k + 1) *
          (2 / (((n + k : ℕ) : ℝ) * paPhi f (n + k + 1))) := by
      change (invT (k + 1))⁻¹ - (invT k)⁻¹ = _
      rw [show (invT (k + 1))⁻¹ - (invT k)⁻¹ =
          (invT k)⁻¹ * (invT (k + 1))⁻¹ * (invT k - invT (k + 1))
        from by field_simp [h0.ne', h1.ne'], hdiff]; rfl
    rw [h_eq]; exact (div_le_div_of_nonneg_right ((pow_two _).le.trans
      (mul_le_mul_of_nonneg_right hratio (inv_pos.mpr h1).le)) (by positivity)).trans_eq (by ring)

private noncomputable def lowerExpProc (f : ℝ → ℝ) (C_f : ℝ) (n : ℕ) (E : Set PASample)
    (B : PASample → Finset ℕ) (k : ℕ) (ω : PASample) : ℝ :=
  E.indicator (fun ω ↦ Real.exp (-lowerTheta f C_f n k * subsetNorm f n B k ω)) ω

private lemma supermartingale_lowerExpProc {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {C_f : ℝ}
    (hC : 0 < C_f) (hsum : PhiTailBound f C_f) {n : ℕ} (hn : 1 ≤ n) {E : Set PASample}
    (hE_meas : MeasurableSet[paFiltration n] E) {B : PASample → Finset ℕ}
    (hB_meas : Measurable[paFiltration n] B) (hB_sub : ∀ ω ∈ E, B ω ⊆ Finset.Icc 1 n) :
    Supermartingale (lowerExpProc f C_f n E B) (paShiftFiltration n) paMeasure := by
  classical
  have hadp : StronglyAdapted (paShiftFiltration n) (lowerExpProc f C_f n E B) := fun k ↦ by
    let : MeasurableSpace PASample := paFiltration (n + k)
    exact (Real.continuous_exp.comp_stronglyMeasurable (((m_nat (m_subsetGraphDeg f (n + k)
      (hB_meas.mono (paFiltration.mono (Nat.le_add_right n k)) le_rfl))).div_const
      _).stronglyMeasurable.const_mul (-lowerTheta f C_f n k))).indicator
      ((paShiftFiltration n).mono (Nat.zero_le k) _ hE_meas)
  have hint : ∀ k, Integrable (lowerExpProc f C_f n E B k) paMeasure := fun k ↦
    int_bdd ((hadp k).mono ((paShiftFiltration n).le k)).measurable (C := 1) fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [lowerExpProc, Set.indicator_of_mem hω, Real.exp_le_one_iff]
        exact ⟨(Real.exp_pos _).le, mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (lowerTheta_step hf hC hsum hn k).1.le)
          (div_nonneg (Nat.cast_nonneg _) (hf.paPhi_pos _).le)⟩
      · simp [lowerExpProc, hω]
  refine supermartingale_nat hadp hint fun k ↦ ?_
  set s := n + k; have hs : 1 ≤ s := (by omega); have hns : n ≤ s := Nat.le_add_right n k
  have hEs := paFiltration.mono hns _ hE_meas
  have hBs : Measurable[paFiltration s] B := hB_meas.mono (paFiltration.mono hns) le_rfl
  obtain ⟨-, -, -, hθstep⟩ := lowerTheta_step hf hC hsum hn k
  obtain ⟨hθ1_0, -, -, -⟩ := lowerTheta_step hf hC hsum hn (k + 1)
  have hps := hf.paPhi_pos s; have hps1 := hf.paPhi_pos (s + 1); have ha := stepSlope_bounds hf hs
  let S (t : ℕ) (ω : PASample) : ℝ := (subsetGraphDeg (paGraph f t ω) (B ω) : ℝ)
  let Δ ω := S (s + 1) ω - S s ω; let c := lowerTheta f C_f n (k + 1) / paPhi f (s + 1)
  have hc0 : 0 ≤ c := by positivity
  let G ω := Real.exp (-c * Δ ω)
  let W := E.indicator fun ω ↦ Real.exp (-lowerTheta f C_f n (k + 1) * (S s ω / paPhi f (s + 1)))
  have hΔ_meas : Measurable Δ := ((m_nat (m_subsetGraphDeg f (s + 1) (hB_meas.mono
    (paFiltration.mono (by omega : n ≤ s + 1)) le_rfl))).mono (paFiltration.le (s + 1))
    le_rfl).sub ((m_nat (m_subsetGraphDeg f s hBs)).mono (paFiltration.le s) le_rfl)
  have hΔ_bdd : ∀ ω, 0 ≤ Δ ω ∧ Δ ω ≤ 2 := fun ω ↦ by
    obtain ⟨hle, hsub⟩ := subsetGraphDeg_succ_sub f hs (B ω) ω
    refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr hle), ?_⟩
    rw [show Δ ω = ((subsetGraphDeg (paGraph f (s + 1) ω) (B ω) - subsetGraphDeg (paGraph f s ω)
      (B ω) : ℕ) : ℝ) from by dsimp only [Δ, S]; rw [Nat.cast_sub hle]]
    exact Nat.cast_le.mpr hsub
  have hG_int : Integrable G paMeasure := int_bdd (Real.continuous_exp.measurable.comp
    (hΔ_meas.const_mul (-c))) (C := 1) fun ω ↦ ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc0) (hΔ_bdd ω).1)⟩
  have hfact : lowerExpProc f C_f n E B (k + 1) = W * G := funext fun ω ↦ by
    by_cases hω : ω ∈ E
    · simp only [lowerExpProc, W, G, Pi.mul_apply, Set.indicator_of_mem hω, subsetNorm, S,
        show n + (k + 1) = s + 1 by omega, ← Real.exp_add]; congr 1; dsimp only [c, Δ, S]; ring
    · simp [lowerExpProc, W, hω]
  have hΔ_int := int_bdd hΔ_meas (C := 2) hΔ_bdd
  have hce_G := ae_ce_mono_quad (s := s) (-c) (c ^ 2) hG_int hΔ_int hΔ_int fun ω ↦ by
    have hexp := Real.exp_le_one_add_add_sq_div_two_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc0) (hΔ_bdd ω).1)
    have hΔ2 : Δ ω ^ 2 ≤ 2 * Δ ω := by nlinarith [(hΔ_bdd ω).1, (hΔ_bdd ω).2]
    dsimp only [G]; nlinarith [sq_nonneg c]
  have hcond_Δ : E.indicator (paMeasure[Δ | paFiltration s]) =ᵐ[paMeasure]
      E.indicator fun ω ↦ stepSlope f s * S s ω := by
    filter_upwards [ae_ind_ce_sub hEs (int_subsetGraphDeg f (by omega : 1 ≤ s + 1)
        (hB_meas.mono (paFiltration.mono (by omega : n ≤ s + 1)) le_rfl))
      (int_subsetGraphDeg f hs hBs) (m_nat (m_subsetGraphDeg f s hBs)).stronglyMeasurable
      (ce_subsetGraphDeg_succ_fun hf hn hns hE_meas hB_meas hB_sub)] with ω hω
    by_cases hωE : ω ∈ E; · simp only [Set.indicator_of_mem hωE] at hω ⊢; rw [hω]; ring
    · simp [hωE]
  have hpull : paMeasure[lowerExpProc f C_f n E B (k + 1) | paShiftFiltration n k] =ᵐ[paMeasure]
      W * paMeasure[G | paFiltration s] := by
    rw [paShiftFiltration_apply, hfact]
    exact condExp_mul_of_stronglyMeasurable_left ((Real.continuous_exp.comp_stronglyMeasurable
      ((((m_nat (m_subsetGraphDeg f s hBs)).div_const _).stronglyMeasurable).const_mul
        _)).indicator hEs) (hfact ▸ hint (k + 1)) hG_int
  filter_upwards [hpull, hce_G, hcond_Δ] with ω hp hGce hΔE
  rw [hp, Pi.mul_apply]; by_cases hω : ω ∈ E
  · have hΔω : paMeasure[Δ | paFiltration s] ω = stepSlope f s * S s ω := by
      simpa [Set.indicator_of_mem hω] using hΔE
    have hEG : paMeasure[G | paFiltration s] ω ≤
        Real.exp ((c ^ 2 - c) * (stepSlope f s * S s ω)) := by
      have hGce' : paMeasure[G | paFiltration s] ω ≤
          1 + (-c) * (stepSlope f s * S s ω) + c ^ 2 * (stepSlope f s * S s ω) := by
        simpa [hΔω] using hGce
      linarith [Real.add_one_le_exp ((c ^ 2 - c) * (stepSlope f s * S s ω))]
    refine (mul_le_mul_of_nonneg_left hEG (by simp [W, hω, (Real.exp_pos _).le])).trans ?_
    simp only [W, lowerExpProc, subsetNorm, S, Set.indicator_of_mem hω, ← Real.exp_add,
      Real.exp_le_exp]
    have hS0 : 0 ≤ S s ω := Nat.cast_nonneg _; have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hslope : c ^ 2 * stepSlope f s * S s ω ≤
        (lowerTheta f C_f n (k + 1)) ^ 2 / ((s : ℝ) * paPhi f (s + 1)) * (S s ω / paPhi f s) := by
      rw [show c ^ 2 * stepSlope f s * S s ω = (lowerTheta f C_f n (k + 1)) ^ 2 * stepSlope f s *
        (S s ω / paPhi f (s + 1)) / paPhi f (s + 1) by dsimp only [c]; ring]
      exact (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ha.2
        (sq_nonneg _)) (div_le_div_of_nonneg_left hS0 hps (phi_mono hf hs (Nat.le_succ s)))
        (div_nonneg hS0 hps1.le) (by positivity)) hps1.le).trans_eq (by ring)
    have hlin : -lowerTheta f C_f n (k + 1) * (S s ω / paPhi f (s + 1)) -
        c * (stepSlope f s * S s ω) = -lowerTheta f C_f n (k + 1) * (S s ω / paPhi f s) := by
      have h1a : 1 + stepSlope f s ≠ 0 := by
        linarith [ha.1, show (0 : ℝ) ≤ 1 / (2 * s) by positivity]
      dsimp only [c]; rw [paPhi_succ_stepSlope f hs]; field_simp [hps.ne', h1a]; ring
    have hθ' := mul_le_mul_of_nonneg_right (by simpa [s] using hθstep) (div_nonneg hS0 hps.le)
    rw [show (n : ℝ) + k = s by push_cast [s]; ring, show n + k = s from rfl] at hθ'; linarith
  · simp [W, lowerExpProc, hω]

/-- **General subset-degree lower-tail theorem**: for `IsEdgeStepFun f`, there exists `c > 0`
such that for `1 ≤ n`, `m > 0`, `paFiltration n`-measurable `E`, and `paFiltration n`-measurable
`B` with `B ω ⊆ Icc 1 n` and `m ≤ subsetGraphDeg (paGraph f n ω) (B ω)` on `E`,
`paMeasure.real (E ∩ {ω | ∃ s ≥ n, subsetGraphDeg (paGraph f s ω) (B ω) < (m / 2) * (φ(s)/φ(n))})
  ≤ Real.exp (-c * m) * paMeasure.real E`. -/
theorem measureReal_exists_subsetGraphDeg_le_of_ge {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    ∃ c > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {m : ℝ}, 0 < m → ∀ {E : Set PASample},
      MeasurableSet[paFiltration n] E → ∀ {B : PASample → Finset ℕ},
        Measurable[paFiltration n] B →
        (∀ ω ∈ E, B ω ⊆ Finset.Icc 1 n ∧ m ≤ (subsetGraphDeg (paGraph f n ω) (B ω) : ℝ)) →
        paMeasure.real (E ∩ {ω : PASample | ∃ s : ℕ, n ≤ s ∧
          (subsetGraphDeg (paGraph f s ω) (B ω) : ℝ) < (m / 2) * (paPhi f s / paPhi f n)}) ≤
          Real.exp (-c * m) * paMeasure.real E := by
  obtain ⟨C_f, hC_pos, hsum⟩ := hf.exists_freedman_paPhi_sum_bound
  refine ⟨1 / (24 * C_f), by positivity, fun {n} hn {m} hm {E} hE {B} hB hEB ↦ ?_⟩
  have hZ := supermartingale_lowerExpProc hf hC_pos hsum hn hE hB fun ω hω ↦ (hEB ω hω).1
  have hpn := hf.paPhi_pos n; let l : ℝ := Real.exp (-m / (8 * C_f))
  refine ville_exp_bound hZ (fun k ω ↦ by
      by_cases hω : ω ∈ E <;> simp [lowerExpProc, hω, (Real.exp_pos _).le])
    (paFiltration.le n _ hE) l (Real.exp (-m / (6 * C_f))) (Real.exp_pos _) ?_ ?_ ?_
  · rintro ω ⟨hωE, s, hns, hs_lt⟩; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hns; refine ⟨k, ?_⟩
    rw [lowerExpProc, Set.indicator_of_mem hωE, show l = Real.exp (-m / (8 * C_f)) from rfl,
      Real.exp_le_exp]
    have hpk := hf.paPhi_pos (n + k)
    have hM_lt : subsetNorm f n B k ω < m / (2 * paPhi f n) := by
      rw [subsetNorm, div_lt_iff₀ hpk]; exact hs_lt.trans_eq (by ring)
    have hprod : lowerTheta f C_f n k * subsetNorm f n B k ω ≤ m / (8 * C_f) :=
      (mul_le_mul (lowerTheta_step hf hC_pos hsum hn k).2.2.1 hM_lt.le
        (div_nonneg (Nat.cast_nonneg _) hpk.le) (by positivity)).trans_eq
        (by field_simp [hpn.ne', hC_pos.ne']; ring)
    rw [neg_mul, neg_div]; linarith
  · intro ω; by_cases hω : ω ∈ E
    · rw [lowerExpProc, Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.exp_le_exp]
      have hM0 : m / paPhi f n ≤ subsetNorm f n B 0 ω := by
        rw [subsetNorm, add_zero]; exact div_le_div_of_nonneg_right (hEB ω hω).2 hpn.le
      have hprod : m / (6 * C_f) ≤ lowerTheta f C_f n 0 * subsetNorm f n B 0 ω :=
        (show m / (6 * C_f) = (paPhi f n / (6 * C_f)) * (m / paPhi f n) by
          field_simp [hpn.ne', hC_pos.ne']).trans_le (mul_le_mul
            (lowerTheta_step hf hC_pos hsum hn 0).2.1 hM0 (div_nonneg hm.le hpn.le)
            (lowerTheta_step hf hC_pos hsum hn 0).1.le)
      rw [neg_mul, neg_div]; linarith
    · simp [lowerExpProc, hω]
  · dsimp only [l]; rw [mul_div_right_comm, ← Real.exp_sub]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_of_eq (by ring))) measureReal_nonneg

/-- Arrival-index block lower tail: for `IsEdgeStepFun f`, there exists `c > 0` such that for
`1 ≤ n`, nonempty `I` (`∀ i ∈ I, 1 ≤ i`), and `paFiltration n`-measurable
`E ⊆ {ω | ∀ i ∈ I, i ≤ vertexCount f n ω}`,
`paMeasure.real (E ∩ {ω | ∃ s ≥ n, ∑ i ∈ I, D_s(i) < (I.card / 2) * (φ(s) / φ(n))})
  ≤ Real.exp (-c * I.card) * paMeasure.real E`. -/
theorem measureReal_exists_sum_vertexDegree_lt {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    ∃ c > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {I : Finset ℕ}, I.Nonempty → (∀ i ∈ I, 1 ≤ i) →
      ∀ {E : Set PASample}, MeasurableSet[paFiltration n] E →
        (E ⊆ {ω : PASample | ∀ i ∈ I, i ≤ vertexCount f n ω}) →
        paMeasure.real (E ∩ {ω : PASample | ∃ s : ℕ, n ≤ s ∧
          (∑ i ∈ I, vertexDegree f s i ω : ℝ) <
            (I.card : ℝ) / 2 * (paPhi f s / paPhi f n)}) ≤
          Real.exp (-c * (I.card : ℝ)) * paMeasure.real E := by
  classical
  obtain ⟨c, hc, hgen⟩ := measureReal_exists_subsetGraphDeg_le_of_ge hf
  refine ⟨c, hc, fun {n} hn {I} hI_ne hI1 {E} hE hEsub ↦ ?_⟩
  let B (ω : PASample) : Finset ℕ :=
    I.biUnion fun i ↦ (Finset.Icc 1 n).filter fun r ↦ arrivalTimeNat f i ω = r
  have hB_meas : Measurable[paFiltration n] B := by
    let : MeasurableSpace PASample := paFiltration n
    rw [measurable_finset_iff]; intro r; by_cases hr : r ∈ Finset.Icc 1 n
    · have heq : {ω : PASample | r ∈ B ω} =
          ⋃ i ∈ I, {ω : PASample | arrivalTimeNat f i ω = r} := by
        ext ω; simp only [B, mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_filter, mem_iUnion]
        exact ⟨fun ⟨i, hi, _, heq⟩ ↦ ⟨i, hi, heq⟩, fun ⟨i, hi, heq⟩ ↦ ⟨i, hi, hr, heq⟩⟩
      exact measurableSet_setOfPred.1 (heq ▸ Finset.measurableSet_biUnion I fun i _ ↦
        paFiltration.mono (Finset.mem_Icc.mp hr).2 _
          (measurableSet_arrivalTimeNat_eq f i (Finset.mem_Icc.mp hr).1))
    · have heq : {ω : PASample | r ∈ B ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω h ↦ by
        simp only [B, mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_filter] at h
        exact hr h.choose_spec.2.1
      exact measurableSet_setOfPred.1 (heq ▸ MeasurableSet.empty)
  have hB_on_E : ∀ ω ∈ E, B ω ⊆ Finset.Icc 1 n ∧ ∀ s : ℕ, n ≤ s →
      ∑ i ∈ I, vertexDegree f s i ω = subsetGraphDeg (paGraph f s ω) (B ω) := fun ω hω ↦ by
    have hvc := hEsub hω
    have himg : B ω = I.image fun i ↦ arrivalTimeNat f i ω := by
      ext r; simp only [B, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨i, hi, _, heq⟩ ↦ ⟨i, hi, heq⟩, fun ⟨i, hi, heq⟩ ↦ ⟨i, hi, heq ▸
        Finset.mem_Icc.mpr ((arrivalTimeNat_le_iff f (hI1 i hi) hn ω).mpr (hvc i hi)), heq⟩⟩
    refine ⟨fun r hr ↦ (Finset.mem_filter.mp (Finset.mem_biUnion.mp hr).choose_spec.2).1,
      fun s hns ↦ ?_⟩
    rw [himg, subsetGraphDeg_def, Finset.sum_image
      ((strictMonoOn_arrivalTimeNat f hn ω).injOn.mono fun i hi ↦ Finset.mem_coe.mpr
        (Finset.mem_Icc.mpr ⟨hI1 i (Finset.mem_coe.mp hi), hvc i (Finset.mem_coe.mp hi)⟩))]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [vertexDegree_def, ite_eq_left_iff.mpr fun hc_not ↦
        absurd ⟨hI1 i hi, (hvc i hi).trans (vertexCount_mono f hns ω)⟩ hc_not]
  have hEB : ∀ ω ∈ E, B ω ⊆ Finset.Icc 1 n ∧
      (I.card : ℝ) ≤ (subsetGraphDeg (paGraph f n ω) (B ω) : ℝ) := fun ω hω ↦ by
    obtain ⟨hsub, hdeg⟩ := hB_on_E ω hω; refine ⟨hsub, ?_⟩; rw [← hdeg n le_rfl]
    have hle_sum : ∑ _i ∈ I, (1 : ℕ) ≤ ∑ i ∈ I, vertexDegree f n i ω := Finset.sum_le_sum
      fun i hi ↦ have hτ := (arrivalTimeNat_le_iff f (hI1 i hi) hn ω).mpr (hEsub hω i hi)
      (vertexDegree_at_arrival f hτ.1 rfl).1.trans (vertexDegree_mono f hτ.2 i ω)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle_sum; exact_mod_cast hle_sum
  refine (measureReal_mono ?_).trans (hgen hn (Nat.cast_pos.mpr hI_ne.card_pos) hE hB_meas hEB)
  rintro ω ⟨hωE, s, hns, hlt⟩; refine ⟨hωE, s, hns, ?_⟩
  rw [← (hB_on_E ω hωE).2 s hns]; exact_mod_cast hlt

/-! ### 3. Lemma 6.1 ([AR22] Theorem 1): All-Time Degree Lower Bound -/

/-- **Lemma 6.1 ([AR22] Theorem 1, `\label{thm:deglowerbound}`)**:
for any edge-step function `f`, there exists `C_f > 0` depending only on `f` such that for every
`N : ℕ`, `1 - exp (-C_f * N) ≤ P(∀ s, ∃ i ∈ Icc 1 N, φ(s) / φ(N) ≤ D_s(i))`. -/
theorem degree_lower_bound {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    ∃ C_f > 0, ∀ N : ℕ,
      1 - Real.exp (-C_f * (N : ℝ)) ≤
        paMeasure.real {ω : PASample |
          ∀ s : ℕ, ∃ i ∈ Finset.Icc 1 N, paPhi f s / paPhi f N ≤ (vertexDegree f s i ω : ℝ)} := by
  obtain ⟨c, hc_pos, hgen⟩ := measureReal_exists_subsetGraphDeg_le_of_ge hf
  refine ⟨2 * c, by positivity, fun N ↦ ?_⟩; rcases N.eq_zero_or_pos with rfl | hN
  · simp
  · let A : Set PASample := {ω |
      ∀ s, ∃ i ∈ Finset.Icc 1 N, paPhi f s / paPhi f N ≤ (vertexDegree f s i ω : ℝ)}
    have hA_meas : MeasurableSet A :=
      (show A = ⋂ s, ⋃ i ∈ Finset.Icc 1 N,
        {ω | paPhi f s / paPhi f N ≤ (vertexDegree f s i ω : ℝ)} by ext ω; simp [A]) ▸
      MeasurableSet.iInter fun s ↦ Finset.measurableSet_biUnion _ fun i _ ↦
        measurableSet_le measurable_const (m_vdeg f s i)
    let F_fail (n : ℕ) : Set PASample := {ω | arrivalTimeNat f N ω = n} ∩
      {ω | ∃ s, n ≤ s ∧ (subsetGraphDeg (paGraph f s ω) (Finset.Icc 1 n) : ℝ) <
        (n : ℝ) * (paPhi f s / paPhi f n)}
    have hsub_fail : Aᶜ ⊆ ⋃ n ∈ Set.Ici N, F_fail n := by
      intro ω hω
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, not_exists, not_and, not_le] at hω
      obtain ⟨s, hs_lt⟩ := hω
      have hs_gt : N < s := by
        by_contra hsN; have hs_le := not_lt.mp hsN
        have hdeg1 : (2 : ℝ) ≤ (vertexDegree f s 1 ω : ℝ) := by
          rcases s.eq_zero_or_pos with rfl | hs1
          · rw [vertexDegree_def, vertexCount_zero]; norm_num
          · exact_mod_cast (show 2 ≤ vertexDegree f 1 1 ω by simp).trans
              (vertexDegree_mono f hs1 1 ω)
        have hphi_le : paPhi f s / paPhi f N ≤ 1 := (div_le_one (hf.paPhi_pos N)).mpr <| by
          rcases s.eq_zero_or_pos with rfl | hs1
          · rw [paPhi_zero, ← paPhi_one f]; exact phi_mono hf le_rfl hN
          · exact phi_mono hf hs1 hs_le
        linarith [hs_lt 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)]
      have hs1 : 1 ≤ s := by omega
      have hsum_lt : (∑ i ∈ Finset.Icc 1 N, (vertexDegree f s i ω : ℝ)) <
          (N : ℝ) * (paPhi f s / paPhi f N) :=
        (Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ hs_lt).trans_eq
          (by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul])
      have hvc_gt : N < vertexCount f s ω := by
        by_contra hle
        have hcast : (∑ i ∈ Finset.Icc 1 N, (vertexDegree f s i ω : ℝ)) = 2 * (s : ℝ) := by
          exact_mod_cast sum_vertexDegree_eq_two_mul f hs1 (not_lt.mp hle) (ω := ω)
        have h1 : paXi f s / paXi f N ≤ 1 := (div_le_one (hf.paXi_pos N)).mpr
          (hf.antitoneOn_paXi (mem_Ici.mpr hN) (mem_Ici.mpr hs1) hs_gt.le)
        rw [hcast, paPhi_eq_mul_paXi f hs1, paPhi_eq_mul_paXi f hN, show (N : ℝ) *
          (((s : ℝ) * paXi f s) / ((N : ℝ) * paXi f N)) = (s : ℝ) * (paXi f s / paXi f N) by
          field_simp [(Nat.cast_pos.mpr hN).ne', (hf.paXi_pos N).ne']] at hsum_lt; nlinarith
      obtain ⟨hτ1, hτs⟩ := (arrivalTimeNat_le_iff f hN hs1 ω).mpr hvc_gt.le
      set n := arrivalTimeNat f N ω; have hvn := vc_eq_arr hτ1 (rfl : arrivalTimeNat f N ω = n)
      have hnN : N ≤ n := by have h := vertexCount_le_max f n ω; rwa [hvn, max_eq_right hτ1] at h
      have hn1 : 1 ≤ n := (Nat.succ_le_of_lt hN).trans hnN
      have hk_id (k : ℕ) (hk : 1 ≤ k) :
          (k : ℝ) * (paPhi f s / paPhi f k) = paPhi f s / paXi f k := by
        rw [paPhi_eq_mul_paXi f hk]
        field_simp [(Nat.cast_pos.mpr hk).ne', (hf.paXi_pos k).ne']
      have hN_ge : (N : ℝ) * (paPhi f s / paPhi f N) ≤ (n : ℝ) * (paPhi f s / paPhi f n) := by
        rw [hk_id N hN, hk_id n hn1]
        exact div_le_div_of_nonneg_left (hf.paPhi_pos s).le (hf.paXi_pos n)
          (hf.antitoneOn_paXi (mem_Ici.mpr hN) (mem_Ici.mpr hn1) hnN)
      have hdeg_le : subsetGraphDeg (paGraph f s ω) (Finset.Icc 1 n) ≤
          ∑ i ∈ Finset.Icc 1 N, vertexDegree f s i ω := by
        rw [subsetGraphDeg_def]
        calc ∑ v ∈ Finset.Icc 1 n, (paGraph f s ω).degree v
            ≤ ∑ v ∈ (Finset.Icc 1 N).image (arrivalTimeNat f · ω), (paGraph f s ω).degree v :=
              Finset.sum_le_sum_of_ne_zero fun v hv hdeg0 ↦ by
                have hv_n : v ∈ V(paGraph f n ω) := by
                  have hv_s : v ∈ V(paGraph f s ω) :=
                    by_contra fun hnv ↦ hdeg0 ((paGraph f s ω).degree_eq_zero_of_notMem hnv)
                  rw [vertexSet_paGraph] at hv_s ⊢
                  exact hv_s.imp_right fun ⟨h2, _, hc⟩ ↦ ⟨h2, (Finset.mem_Icc.mp hv).2, hc⟩
                obtain ⟨i, hi_m, rfl⟩ := ((bijOn_arrivalTimeNat f hn1 ω).surjOn) hv_n
                rw [Finset.mem_coe, Finset.mem_Icc, hvn] at hi_m
                exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hi_m)
          _ ≤ ∑ i ∈ Finset.Icc 1 N, (paGraph f s ω).degree (arrivalTimeNat f i ω) :=
              Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
          _ = ∑ i ∈ Finset.Icc 1 N, vertexDegree f s i ω := Finset.sum_congr rfl fun i hi ↦ by
              have hm := Finset.mem_Icc.mp hi; rw [vertexDegree_def, ite_eq_left_iff.mpr fun h ↦
                absurd ⟨hm.1, hm.2.trans (hvn ▸ vertexCount_mono f hτs ω)⟩ h]
      exact mem_biUnion hnN ⟨rfl, s, hτs,
        lt_of_le_of_lt (by exact_mod_cast hdeg_le) (hsum_lt.trans_le hN_ge)⟩
    have hterm : ∀ n ∈ Set.Ici N, paMeasure.real (F_fail n) ≤ Real.exp (-(2 * c) * (N : ℝ)) *
        paMeasure.real {ω : PASample | arrivalTimeNat f N ω = n} := fun n hnN ↦ by
      have hn1 : 1 ≤ n := (Nat.succ_le_of_lt hN).trans (mem_Ici.mp hnN)
      have hbd := hgen hn1 (m := (2 * n : ℝ)) (by positivity)
        (measurableSet_arrivalTimeNat_eq f N hn1) (B := fun _ ↦ Finset.Icc 1 n)
        measurable_const fun ω _ ↦ ⟨Finset.Subset.rfl, by
          rw [subsetGraphDeg_def]; have hsum := sum_degree_Icc_paGraph f n ω
          rw [max_eq_right hn1] at hsum; exact_mod_cast hsum.symm.le⟩
      refine (measureReal_mono ?_).trans (hbd.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) measureReal_nonneg))
      · rintro ω ⟨h1, s, h2, h3⟩; exact ⟨h1, s, h2, by linarith⟩
      · have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr (mem_Ici.mp hnN); nlinarith
    have hpw : Pairwise fun m n ↦ Disjoint
        {ω : PASample | arrivalTimeNat f N ω = m} {ω : PASample | arrivalTimeNat f N ω = n} :=
      fun m n hmn ↦ Set.disjoint_left.mpr fun ω hm hn ↦ hmn (hm.symm.trans hn)
    have hm_τ : ∀ n : ℕ, MeasurableSet {ω : PASample | arrivalTimeNat f N ω = n} := fun n ↦ by
      rcases n.eq_zero_or_pos with rfl | hn1
      · exact (show {ω : PASample | arrivalTimeNat f N ω = 0} =
          (⋃ k : ℕ, {ω : PASample | arrivalTimeNat f N ω = k + 1})ᶜ by
            ext ω; cases h : arrivalTimeNat f N ω <;> simp [h]) ▸ (MeasurableSet.iUnion fun k ↦
          paFiltration.le (k + 1) _ (measurableSet_arrivalTimeNat_eq f N (Nat.succ_pos k))).compl
      · exact paFiltration.le n _ (measurableSet_arrivalTimeNat_eq f N hn1)
    have hENN : paMeasure Aᶜ ≤ ENNReal.ofReal (Real.exp (-(2 * c) * (N : ℝ))) :=
      calc paMeasure Aᶜ ≤ paMeasure (⋃ n ∈ Set.Ici N, F_fail n) := measure_mono hsub_fail
        _ ≤ ∑' n : Set.Ici N, paMeasure (F_fail n) := measure_biUnion_le _ (Set.to_countable _) _
        _ ≤ ∑' n : Set.Ici N, ENNReal.ofReal (Real.exp (-(2 * c) * (N : ℝ))) *
              paMeasure {ω | arrivalTimeNat f N ω = n.1} := tsum_le_tsum fun ⟨n, hnN⟩ ↦ by
              have hle := ENNReal.ofReal_le_ofReal (hterm n hnN)
              rwa [ofReal_measureReal, ENNReal.ofReal_mul (Real.exp_pos _).le,
                ofReal_measureReal] at hle
        _ = ENNReal.ofReal (Real.exp (-(2 * c) * (N : ℝ))) *
              ∑' n : Set.Ici N, paMeasure {ω | arrivalTimeNat f N ω = n.1} := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (Real.exp (-(2 * c) * (N : ℝ))) *
              ∑' n : ℕ, paMeasure {ω | arrivalTimeNat f N ω = n} :=
            mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_injective Subtype.val_injective
              (fun n : ℕ ↦ paMeasure {ω | arrivalTimeNat f N ω = n})) bot_le
        _ = ENNReal.ofReal (Real.exp (-(2 * c) * (N : ℝ))) := by
            rw [← measure_iUnion hpw hm_τ, show (⋃ n : ℕ, {ω : PASample |
              arrivalTimeNat f N ω = n}) = Set.univ by ext ω; simp, measure_univ, mul_one]
    have hcomp : paMeasure.real Aᶜ ≤ Real.exp (-(2 * c) * (N : ℝ)) := by
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal
    rw [measureReal_compl hA_meas, probReal_univ] at hcomp; linarith

/-! ### 4. Upper-Tail Ville Supermartingale ([ARV23] Lemma 5) -/

private lemma ae_ce_ind_sq_sub_le {s : ℕ} {A : Set PASample}
    (hA : MeasurableSet[paFiltration s] A) {Δ rhs : PASample → ℝ} (hΔ_meas : Measurable Δ)
    (hΔ0 : ∀ ω, 0 ≤ Δ ω) (hΔ2 : ∀ ω, Δ ω ≤ 2)
    (hce : A.indicator (paMeasure[Δ | paFiltration s]) =ᵐ[paMeasure] A.indicator rhs) :
    paMeasure[A.indicator fun ω ↦ (Δ ω - rhs ω) ^ 2 | paFiltration s] ≤ᵐ[paMeasure]
      A.indicator fun ω ↦ 2 * rhs ω := by
  have hm := paFiltration.le s; set ce := paMeasure[Δ | paFiltration s]
  have hΔ_int := int_bdd hΔ_meas (C := 2) fun ω ↦ ⟨hΔ0 ω, hΔ2 ω⟩
  have hΔ2_int := int_bdd (hΔ_meas.pow_const 2) (C := 4) fun ω ↦
    ⟨sq_nonneg _, by nlinarith [hΔ0 ω, hΔ2 ω]⟩
  have hce_nn := condExp_nonneg (μ := paMeasure) (m := paFiltration s) (.of_forall hΔ0)
  have hce_le2 : ce ≤ᵐ[paMeasure] fun _ ↦ (2 : ℝ) :=
    (condExp_mono hΔ_int (integrable_const (2 : ℝ)) (.of_forall hΔ2)).trans
      (EventuallyEq.of_eq (condExp_const hm (2 : ℝ))).le
  have hce_sm : StronglyMeasurable ce := stronglyMeasurable_condExp.mono hm
  have hce2_int : Integrable (fun ω ↦ ce ω ^ 2) paMeasure :=
    Integrable.of_bound (hce_sm.pow 2).aestronglyMeasurable 4 (by
      filter_upwards [hce_nn, hce_le2] with ω ha hb
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [show 0 ≤ ce ω from ha, show ce ω ≤ 2 from hb])
  have hprod_int : Integrable (fun ω ↦ ce ω * Δ ω) paMeasure :=
    Integrable.of_bound (hce_sm.aestronglyMeasurable.mul hΔ_meas.aestronglyMeasurable) 4 (by
      filter_upwards [hce_nn, hce_le2] with ω ha hb
      rw [Real.norm_of_nonneg (mul_nonneg ha (hΔ0 ω))]
      nlinarith [show 0 ≤ ce ω from ha, show ce ω ≤ 2 from hb, hΔ0 ω, hΔ2 ω])
  have hvar_eq : (fun ω ↦ (Δ ω - ce ω) ^ 2) =
      ((fun ω ↦ Δ ω ^ 2) - (2 : ℝ) • fun ω ↦ ce ω * Δ ω) + fun ω ↦ ce ω ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hvar_int := hvar_eq ▸ (hΔ2_int.sub (hprod_int.smul (2 : ℝ))).add hce2_int
  have hle_2Δ : paMeasure[fun ω ↦ Δ ω ^ 2 | paFiltration s] ≤ᵐ[paMeasure] (2 : ℝ) • ce :=
    (condExp_mono hΔ2_int (hΔ_int.const_mul (2 : ℝ)) (.of_forall fun ω ↦ by
      nlinarith [hΔ0 ω, hΔ2 ω])).trans (condExp_smul (2 : ℝ) Δ (paFiltration s)).le
  have hvar : paMeasure[fun ω ↦ (Δ ω - ce ω) ^ 2 | paFiltration s] ≤ᵐ[paMeasure] (2 : ℝ) • ce := by
    have hce_sq : paMeasure[fun ω ↦ ce ω ^ 2 | paFiltration s] = fun ω ↦ ce ω ^ 2 :=
      condExp_of_stronglyMeasurable hm
        ((stronglyMeasurable_condExp (μ := paMeasure) (f := Δ) (m := paFiltration s)).pow 2)
        hce2_int
    filter_upwards [condExp_add (hΔ2_int.sub (hprod_int.smul (2 : ℝ))) hce2_int (paFiltration s),
      condExp_sub hΔ2_int (hprod_int.smul (2 : ℝ)) (paFiltration s),
      condExp_smul (2 : ℝ) (fun ω ↦ ce ω * Δ ω) (paFiltration s),
      condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp (μ := paMeasure) (f := Δ)
        (m := paFiltration s)) hprod_int hΔ_int, hle_2Δ] with ω ha1 ha2 hsm hp h2Δ
    rw [hvar_eq, ha1]; simp only [Pi.add_apply]
    rw [ha2]; simp only [Pi.sub_apply]
    rw [hce_sq, hsm]; simp only [Pi.smul_apply, smul_eq_mul] at h2Δ ⊢
    rw [show paMeasure[fun ω ↦ ce ω * Δ ω | paFiltration s] ω =
      paMeasure[paMeasure[Δ | paFiltration s] * Δ | paFiltration s] ω from rfl, hp]
    simp only [Pi.mul_apply]
    nlinarith [sq_nonneg (ce ω), show paMeasure[Δ | paFiltration s] ω = ce ω from rfl]
  have h_ae : A.indicator (fun ω ↦ (Δ ω - rhs ω) ^ 2) =ᵐ[paMeasure]
      A.indicator fun ω ↦ (Δ ω - ce ω) ^ 2 := by
    filter_upwards [hce] with ω hω
    by_cases hωA : ω ∈ A
    · have hceω : ce ω = rhs ω := by simpa [Set.indicator_of_mem hωA] using hω
      simp only [Set.indicator_of_mem hωA, hceω]
    · simp [hωA]
  filter_upwards [condExp_congr_ae h_ae, condExp_indicator hvar_int hA, hvar, hce]
    with ω h1 h2 h3 h4
  rw [h1, h2]; by_cases hωA : ω ∈ A
  · have hceω : ce ω = rhs ω := by simpa [Set.indicator_of_mem hωA] using h4
    simp only [Set.indicator_of_mem hωA, Pi.smul_apply, smul_eq_mul, hceω] at h3 ⊢; exact h3
  · simp [hωA]

private lemma vertexDegree_succ_le_add_two (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (i : ℕ)
    (ω : PASample) : vertexDegree f (s + 1) i ω ≤ vertexDegree f s i ω + 2 := by
  by_cases h1 : 1 ≤ i ∧ i ≤ vertexCount f (s + 1) ω
  · by_cases h2 : 1 ≤ i ∧ i ≤ vertexCount f s ω
    · rw [vertexDegree_def, vertexDegree_def, ite_eq_left_iff.mpr fun c ↦ absurd h1 c,
        ite_eq_left_iff.mpr fun c ↦ absurd h2 c]
      have he : s + 1 ∉ E(paGraph f s ω) := by rw [edgeSet_paGraph, max_eq_right hs]; simp
      rw [paGraph_succ f hs ω]; dsimp only
      split_ifs <;> rw [degree_addLink (finite_edgeSet_paGraph f s ω) he] <;> split_ifs <;> omega
    · have h_arr : arrivalTimeNat f i ω = s + 1 := by
        have hle := (arrivalTimeNat_le_iff f h1.1 (by omega : 1 ≤ s + 1) ω).mpr h1.2
        have hnot : ¬ (1 ≤ arrivalTimeNat f i ω ∧ arrivalTimeNat f i ω ≤ s) := fun hle_s ↦
          h2 ⟨h1.1, (arrivalTimeNat_le_iff f h1.1 hs ω).mp hle_s⟩
        omega
      rw [vertexDegree_at_arrival_of_two_le f (by omega : 2 ≤ s + 1) h_arr]; omega
  · rw [vertexDegree_def, ite_eq_right_iff.mpr fun c ↦ absurd c h1]; omega

private noncomputable def upperM (f : ℝ → ℝ) (i n m : ℕ) (ω : PASample) : ℝ :=
  (vertexDegree f (n + m) i ω : ℝ) / paPhi f (n + m)

private noncomputable def upperHitTime (f : ℝ → ℝ) (i n : ℕ) (L : ℝ) (ω : PASample) : WithTop ℕ :=
  hittingAfter (upperM f i n) (Set.Ici L) 0 ω

private lemma isStoppingTime_upperHitTime (f : ℝ → ℝ) (i n : ℕ) (L : ℝ) :
    IsStoppingTime (paShiftFiltration n) (upperHitTime f i n L) :=
  Adapted.isStoppingTime_hittingAfter (fun k ↦ by
    let : MeasurableSpace PASample := paShiftFiltration n k
    exact (m_vdeg_filt f (n + k) i).div_const _) measurableSet_Ici

private noncomputable def upperTheta (f : ℝ → ℝ) (n : ℕ) (C_sum : ℝ) : ℝ :=
  paPhi f n / (16 * C_sum)

private noncomputable def upperA (f : ℝ → ℝ) (n : ℕ) (α C_sum : ℝ) (k : ℕ) : ℝ :=
  upperTheta f n C_sum ^ 2 * (2 * α / paPhi f n) *
    ∑ r ∈ Finset.Ico n (n + k), 1 / ((r : ℝ) * paPhi f (r + 1))

private noncomputable def upperExpProc (f : ℝ → ℝ) (i n : ℕ) (α C_sum : ℝ)
    (k : ℕ) (ω : PASample) : ℝ :=
  ({ω' : PASample | arrivalTimeNat f i ω' = n}).indicator (fun ω' ↦
    Real.exp (upperTheta f n C_sum *
      stoppedProcess (upperM f i n) (upperHitTime f i n (α / paPhi f n)) k ω' -
      upperA f n α C_sum k)) ω

private lemma exp_eighth_le_two : Real.exp (1 / 8) ≤ 2 := by
  linarith [Real.exp_le_one_add_add_sq_div_of_le (le_refl (1 / 8 : ℝ)) (by norm_num)
    (by norm_num : (1 / 8 : ℝ) < 3)]

private lemma supermartingale_upperExpProc {f : ℝ → ℝ} (hf : IsEdgeStepFun f) {i n : ℕ}
    (hi : 1 ≤ i) (hn : 1 ≤ n) {α C_sum : ℝ} (hα : 4 < α) (hC_sum : 1 ≤ C_sum) :
    Supermartingale (upperExpProc f i n α C_sum) (paShiftFiltration n) paMeasure := by
  classical
  let E : Set PASample := {ω | arrivalTimeNat f i ω = n}
  have hE := measurableSet_arrivalTimeNat_eq f i hn
  let L := α / paPhi f n; let θ := upperTheta f n C_sum; let M := upperM f i n
  let τ := upperHitTime f i n L; let Ms := stoppedProcess M τ
  have hpn := hf.paPhi_pos n; have hθ0 : 0 < θ := div_pos hpn (by linarith)
  have hτ := isStoppingTime_upperHitTime f i n L
  have hMs_adp : StronglyAdapted (paShiftFiltration n) Ms :=
    StronglyAdapted.stoppedProcess_of_discrete (fun k ↦ by
      let : MeasurableSpace PASample := paShiftFiltration n k
      exact ((m_vdeg_filt f (n + k) i).div_const _).stronglyMeasurable) hτ
  have hadp : StronglyAdapted (paShiftFiltration n) (upperExpProc f i n α C_sum) := fun k ↦
    (Real.continuous_exp.comp_stronglyMeasurable (((hMs_adp k).const_mul θ).sub
      (stronglyMeasurable_const (b := upperA f n α C_sum k)))).indicator
      ((paShiftFiltration n).mono (Nat.zero_le k) _ hE)
  have hint : ∀ k, Integrable (upperExpProc f i n α C_sum k) paMeasure := fun k ↦
    int_bdd ((hadp k).mono ((paShiftFiltration n).le k)).measurable
      (C := Real.exp (θ * (2 * ((n + k : ℕ) : ℝ) / paPhi f n))) fun ω ↦ by
      by_cases hω : ω ∈ E
      · have hA_nn : 0 ≤ upperA f n α C_sum k := mul_nonneg (mul_nonneg (sq_nonneg _)
          (div_nonneg (by linarith) hpn.le)) (Finset.sum_nonneg fun r _ ↦ recip_nn hf r)
        set t := (min (k : WithTop ℕ) (τ ω)).untopA
        have htk : t ≤ k := WithTop.untopA_le (min_le_left _ _)
        have hvd := Nat.cast_le (α := ℝ).mpr (vertexDegree_le_two_mul_max f (n + t) i ω)
        rw [max_eq_right (by omega : 1 ≤ n + t)] at hvd
        have hM_le : Ms k ω ≤ 2 * ((n + k : ℕ) : ℝ) / paPhi f n :=
          (div_le_div_of_nonneg_right (hvd.trans (by push_cast; gcongr))
            (hf.paPhi_pos _).le).trans (div_le_div_of_nonneg_left (by positivity) hpn
            (phi_mono hf hn (by omega)))
        rw [upperExpProc, Set.indicator_of_mem hω, Real.exp_le_exp]
        exact ⟨(Real.exp_pos _).le, by nlinarith [hθ0.le]⟩
      · rw [upperExpProc, Set.indicator_of_notMem hω]; exact ⟨le_rfl, (Real.exp_pos _).le⟩
  refine supermartingale_nat hadp hint fun k ↦ ?_
  set s := n + k; have hs : 1 ≤ s := (by omega); have hns : n ≤ s := Nat.le_add_right n k
  have hEs := paFiltration.mono hns _ hE
  have hps := hf.paPhi_pos s; have hps1 := hf.paPhi_pos (s + 1)
  have hps1_eq := paPhi_succ_stepSlope f hs; have ha_bounds := stepSlope_bounds hf hs
  let actSet : Set PASample := E ∩ {ω | (k : WithTop ℕ) < τ ω}
  have hact_k : MeasurableSet[paFiltration s] actSet := hEs.inter <|
    (show {ω : PASample | (k : WithTop ℕ) < τ ω} = {ω | τ ω ≤ (k : WithTop ℕ)}ᶜ by
      ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_le]) ▸ (hτ.measurableSet_le k).compl
  have hact_top : MeasurableSet actSet := paFiltration.le s _ hact_k
  let D (t : ℕ) (ω : PASample) : ℝ := (vertexDegree f t i ω : ℝ)
  let Δdeg ω := D (s + 1) ω - D s ω; let μ ω := stepSlope f s * D s ω
  have hΔdeg_meas : Measurable Δdeg := (m_vdeg f (s + 1) i).sub (m_vdeg f s i)
  have hΔdeg_bdd : ∀ ω, 0 ≤ Δdeg ω ∧ Δdeg ω ≤ 2 := fun ω ↦
    ⟨sub_nonneg.mpr (Nat.cast_le.mpr (vertexDegree_mono f (Nat.le_succ s) i ω)), by
      have : D (s + 1) ω ≤ D s ω + 2 := by
        dsimp only [D]; exact_mod_cast vertexDegree_succ_le_add_two f hs i ω
      dsimp only [Δdeg, D]; linarith⟩
  have hce_Δdeg : actSet.indicator (paMeasure[Δdeg | paFiltration s]) =ᵐ[paMeasure]
      actSet.indicator μ := by
    have hcond_I := condExp_indicator_sum_vertexDegree_succ hf hs {i} hact_k
      fun ω ⟨hωE, _⟩ x hx ↦ Finset.mem_singleton.mp hx ▸
        ⟨hi, (vc_eq_arr hn hωE).symm.le.trans (vertexCount_mono f hns ω)⟩
    have hce_s1 : paMeasure[actSet.indicator (D (s + 1)) | paFiltration s] =ᵐ[paMeasure]
        actSet.indicator fun ω ↦ (1 + 1 / (s : ℝ) - f (((s + 1 : ℕ) : ℝ)) / (2 * s)) * D s ω := by
      simpa only [Finset.sum_singleton] using hcond_I
    filter_upwards [ae_ind_ce_sub hact_k (int_vdeg f (s + 1) i) (int_vdeg f s i)
      (m_vdeg_filt f s i).stronglyMeasurable hce_s1] with ω hω
    by_cases hωa : ω ∈ actSet
    · simp only [Set.indicator_of_mem hωa] at hω ⊢; rw [hω]; dsimp only [μ, stepSlope]; ring
    · simp [hωa]
  let Y ω := (Δdeg ω - μ ω) / paPhi f (s + 1)
  have hMs_act : ∀ ω ∈ actSet, Ms (k + 1) ω = Ms k ω + Y ω := fun ω ⟨_, hstop⟩ ↦ by
    have hle1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
      cases hτw : τ ω with
      | top => exact le_top
      | coe m =>
        rw [mem_ofPred_eq, hτw] at hstop
        exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hstop)
    dsimp only [Ms, Y]; rw [stoppedProcess_eq_of_le (i := k + 1) hle1,
      stoppedProcess_eq_of_le (i := k) hstop.le]
    dsimp only [M, upperM, Δdeg, μ, D]
    rw [show n + (k + 1) = s + 1 by omega, show n + k = s by omega, hps1_eq]
    have h1a : 1 + stepSlope f s ≠ 0 := by
      linarith [ha_bounds.1, show (0 : ℝ) ≤ 1 / (2 * s) by positivity]
    field_simp [hps.ne', h1a]; ring
  have hMs_stop : ∀ ω, ¬ (k : WithTop ℕ) < τ ω → Ms (k + 1) ω = Ms k ω := fun ω hstop ↦ by
    have hle := not_lt.mp hstop; dsimp only [Ms]
    rw [stoppedProcess_eq_of_ge (i := k + 1) (hle.trans (WithTop.coe_le_coe.mpr (Nat.le_succ k))),
      stoppedProcess_eq_of_ge (i := k) hle]
  have hY_meas : Measurable Y := (hΔdeg_meas.sub ((m_vdeg f s i).const_mul _)).div_const _
  have hY_bdd : ∀ ω, |Y ω| ≤ 2 / paPhi f (s + 1) := fun ω ↦ by
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hD_le : D s ω ≤ 2 * (s : ℝ) := by
      have := vertexDegree_le_two_mul_max f s i ω
      rw [max_eq_right hs] at this; dsimp only [D]; exact_mod_cast this
    have hsd : 0 ≤ μ ω ∧ μ ω ≤ 2 :=
      ⟨mul_nonneg (by linarith [ha_bounds.1, show (0 : ℝ) ≤ 1 / (2 * s) by positivity])
          (Nat.cast_nonneg _),
        (mul_le_mul ha_bounds.2 hD_le (Nat.cast_nonneg _) (by positivity)).trans_eq
          (by field_simp [hs0.ne'])⟩
    dsimp only [Y]; rw [abs_div, abs_of_pos hps1]
    exact div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by linarith [(hΔdeg_bdd ω).1, hsd.2], by linarith [(hΔdeg_bdd ω).2, hsd.1]⟩)
      hps1.le
  have hθY_le : ∀ ω, θ * Y ω ≤ 1 / 8 := fun ω ↦
    calc θ * Y ω ≤ (paPhi f n / (16 * C_sum)) * (2 / paPhi f (s + 1)) :=
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hY_bdd ω)) hθ0.le
      _ ≤ (paPhi f n / (16 * C_sum)) * (2 / paPhi f n) := by
          gcongr; exact phi_mono hf hn (by omega)
      _ = 1 / (8 * C_sum) := by field_simp [hpn.ne']; ring
      _ ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hD_act_lt : ∀ ω ∈ actSet, D s ω < α * (paPhi f s / paPhi f n) := fun ω ⟨_, hstop⟩ ↦ by
    have hM_lt : M k ω < L := by_contra fun hge ↦ not_le.mpr hstop
      (hittingAfter_le_iff.mpr ⟨k, ⟨Nat.zero_le k, le_rfl⟩, not_lt.mp hge⟩)
    dsimp only [M, upperM, L, D] at hM_lt ⊢
    rw [show n + k = s by omega, div_lt_div_iff₀ hps hpn] at hM_lt
    rw [mul_div_assoc', lt_div_iff₀ hpn]; linarith
  let W := E.indicator fun ω ↦ Real.exp (θ * Ms k ω - upperA f n α C_sum (k + 1))
  let G ω := Real.exp (θ * actSet.indicator Y ω)
  have hG_int : Integrable G paMeasure := int_bdd
    (Real.continuous_exp.measurable.comp ((hY_meas.indicator hact_top).const_mul θ))
    (C := Real.exp (1 / 8)) fun ω ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr <| by
      by_cases hω : ω ∈ actSet; · rw [Set.indicator_of_mem hω]; exact hθY_le ω
      · simp [hω]⟩
  have hfact : upperExpProc f i n α C_sum (k + 1) = W * G := funext fun ω ↦ by
    change (E.indicator fun ω' ↦
      Real.exp (θ * Ms (k + 1) ω' - upperA f n α C_sum (k + 1))) ω = (W * G) ω
    dsimp only [W, G]; by_cases hωE : ω ∈ E
    · rw [Set.indicator_of_mem hωE, Pi.mul_apply, Set.indicator_of_mem hωE, ← Real.exp_add]
      by_cases hstop : (k : WithTop ℕ) < τ ω
      · rw [Set.indicator_of_mem (⟨hωE, hstop⟩ : ω ∈ actSet), hMs_act ω ⟨hωE, hstop⟩]
        congr 1; ring
      · rw [Set.indicator_of_notMem (show ω ∉ actSet from fun h ↦ hstop h.2), mul_zero, add_zero,
          hMs_stop ω hstop]
    · rw [Set.indicator_of_notMem hωE, Pi.mul_apply, Set.indicator_of_notMem hωE, zero_mul]
  have hY_int : Integrable (actSet.indicator Y) paMeasure :=
    (Integrable.of_bound hY_meas.aestronglyMeasurable (2 / paPhi f (s + 1))
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hY_bdd ω)).indicator hact_top
  have hY2_int : Integrable (actSet.indicator fun ω ↦ Y ω ^ 2) paMeasure :=
    (int_bdd (hY_meas.pow_const 2) (C := (2 / paPhi f (s + 1)) ^ 2) fun ω ↦ ⟨sq_nonneg _, by
      rw [← sq_abs (Y ω)]; gcongr; exact hY_bdd ω⟩).indicator hact_top
  have hce_G := ae_ce_mono_quad (s := s) θ (θ ^ 2) hG_int hY_int hY2_int fun ω ↦ by
    dsimp only [G]; by_cases hω : ω ∈ actSet
    · simp only [Set.indicator_of_mem hω]
      have hexp := Real.exp_le_one_add_add_sq_div_of_le (hθY_le ω)
        (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 3)
      have hdiv : (θ * Y ω) ^ 2 / (2 * (1 - 1 / 8 / 3)) ≤ θ ^ 2 * Y ω ^ 2 := by
        rw [show (θ * Y ω) ^ 2 = θ ^ 2 * Y ω ^ 2 by ring]
        exact div_le_self (mul_nonneg (sq_nonneg θ) (sq_nonneg (Y ω))) (by norm_num)
      linarith
    · simp [hω]
  have hce_Y : paMeasure[actSet.indicator Y | paFiltration s] =ᵐ[paMeasure] 0 := by
    have hce_num := ae_ce_ind_sub_eq_zero hact_k (int_bdd hΔdeg_meas (C := 2) hΔdeg_bdd)
      ((int_vdeg f s i).const_mul (stepSlope f s))
      ((m_vdeg_filt f s i).const_mul _).stronglyMeasurable hce_Δdeg
    rw [show actSet.indicator Y = (paPhi f (s + 1))⁻¹ • actSet.indicator fun ω ↦ Δdeg ω - μ ω from
        funext fun ω ↦ by by_cases hω : ω ∈ actSet <;> simp [hω, Y, smul_eq_mul, inv_mul_eq_div]]
    filter_upwards [condExp_smul (μ := paMeasure) (paPhi f (s + 1))⁻¹
        (actSet.indicator fun ω ↦ Δdeg ω - μ ω) (paFiltration s), hce_num] with ω hsm h0
    rw [hsm, Pi.smul_apply, h0]; simp
  have hce_Y2 : paMeasure[actSet.indicator fun ω ↦ Y ω ^ 2 | paFiltration s] ≤ᵐ[paMeasure]
      actSet.indicator fun ω ↦ 2 * μ ω / paPhi f (s + 1) ^ 2 := by
    rw [show (actSet.indicator fun ω ↦ Y ω ^ 2) = (paPhi f (s + 1) ^ 2)⁻¹ •
      actSet.indicator fun ω ↦ (Δdeg ω - μ ω) ^ 2 from funext fun ω ↦ by
        by_cases hω : ω ∈ actSet <;> simp [hω, Y, smul_eq_mul, inv_mul_eq_div]; ring]
    filter_upwards [condExp_smul (paPhi f (s + 1) ^ 2)⁻¹
        (actSet.indicator fun ω ↦ (Δdeg ω - μ ω) ^ 2) (paFiltration s),
      ae_ce_ind_sq_sub_le hact_k hΔdeg_meas (fun ω ↦ (hΔdeg_bdd ω).1) (fun ω ↦ (hΔdeg_bdd ω).2)
        hce_Δdeg] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]; by_cases hωa : ω ∈ actSet
    · simp only [Set.indicator_of_mem hωa] at h2 ⊢
      rw [inv_mul_eq_div]; exact (div_le_div_of_nonneg_right h2 (sq_nonneg _)).trans_eq (by ring)
    · simp only [Set.indicator_of_notMem hωa] at h2 ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg _)) h2
  have hpull : paMeasure[upperExpProc f i n α C_sum (k + 1) | paShiftFiltration n k] =ᵐ[paMeasure]
      W * paMeasure[G | paFiltration s] := by
    rw [paShiftFiltration_apply, hfact]
    exact condExp_mul_of_stronglyMeasurable_left ((Real.continuous_exp.comp_stronglyMeasurable
      (((hMs_adp k).const_mul θ).sub
        (stronglyMeasurable_const (b := upperA f n α C_sum (k + 1))))).indicator hEs)
      (hfact ▸ hint (k + 1)) hG_int
  filter_upwards [hpull, hce_G, hce_Y, hce_Y2] with ω hp hGce h0 h2
  rw [hp, Pi.mul_apply]
  have hvar_bd : actSet.indicator (fun ω ↦ 2 * μ ω / paPhi f (s + 1) ^ 2) ω ≤
      (2 * α / paPhi f n) * (1 / ((s : ℝ) * paPhi f (s + 1))) := by
    by_cases hωa : ω ∈ actSet
    · rw [Set.indicator_of_mem hωa]; have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      calc 2 * (stepSlope f s * D s ω) / paPhi f (s + 1) ^ 2
          ≤ 2 * (1 / (s : ℝ) * (α * (paPhi f s / paPhi f n))) / paPhi f (s + 1) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul ha_bounds.2
              (hD_act_lt ω hωa).le (Nat.cast_nonneg _) (by positivity)) zero_le_two) (sq_nonneg _)
        _ = (2 * α / paPhi f n) * (paPhi f s / paPhi f (s + 1)) *
              (1 / ((s : ℝ) * paPhi f (s + 1))) := by field_simp [hs0.ne', hps1.ne', hpn.ne']
        _ ≤ (2 * α / paPhi f n) * 1 * (1 / ((s : ℝ) * paPhi f (s + 1))) := by
            gcongr; exact (div_le_one hps1).mpr (phi_mono hf hs (Nat.le_succ s))
        _ = (2 * α / paPhi f n) * (1 / ((s : ℝ) * paPhi f (s + 1))) := by ring
    · rw [Set.indicator_of_notMem hωa]; positivity
  have hG_bd : paMeasure[G | paFiltration s] ω ≤
      Real.exp (upperA f n α C_sum (k + 1) - upperA f n α C_sum k) := by
    have hA_diff : upperA f n α C_sum (k + 1) - upperA f n α C_sum k =
        θ ^ 2 * (2 * α / paPhi f n) * (1 / ((s : ℝ) * paPhi f (s + 1))) := by
      simp only [upperA, show n + (k + 1) = n + k + 1 by omega,
        Finset.sum_Ico_succ_top (Nat.le_add_right n k), s]; dsimp only [θ]; ring
    rw [h0, Pi.zero_apply, mul_zero, add_zero] at hGce
    linarith [Real.add_one_le_exp (upperA f n α C_sum (k + 1) - upperA f n α C_sum k),
      show paMeasure[G | paFiltration s] ω ≤ 1 + θ ^ 2 * (2 * α / paPhi f n) *
        (1 / ((s : ℝ) * paPhi f (s + 1))) from by nlinarith [sq_nonneg θ, hGce, h2, hvar_bd]]
  by_cases hωE : ω ∈ E
  · refine (mul_le_mul_of_nonneg_left hG_bd (by simp [W, hωE, (Real.exp_pos _).le])).trans_eq ?_
    change E.indicator (fun ω' ↦ Real.exp (θ * Ms k ω' - upperA f n α C_sum (k + 1))) ω *
        Real.exp (upperA f n α C_sum (k + 1) - upperA f n α C_sum k) =
      (E.indicator fun ω' ↦ Real.exp (θ * Ms k ω' - upperA f n α C_sum k)) ω
    rw [Set.indicator_of_mem hωE, Set.indicator_of_mem hωE, ← Real.exp_add]; congr 1; ring
  · dsimp only [W]
    rw [Set.indicator_of_notMem hωE, zero_mul, upperExpProc, Set.indicator_of_notMem hωE]

/-- **Upper-tail degree concentration ([ARV23] Lemma 5, `\label{e:valesin_deg_upperbound}`)**:
for `IsEdgeStepFun f`, there exists `C_f > 0` such that for `1 ≤ i`, `1 ≤ n`, and `α > 1`,
`paMeasure.real ({ω | ∃ s, α * (φ(s) / φ(n)) ≤ D_s(i)} ∩ {ω | τ_i = n})
  ≤ C_f⁻¹ * Real.exp (-C_f * α) * paMeasure.real {ω | τ_i = n}`. -/
theorem measureReal_exists_vertexDegree_ge_inter_arrival {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    ∃ C_f > 0, ∀ {i n : ℕ}, 1 ≤ i → 1 ≤ n → ∀ {α : ℝ}, 1 < α →
      paMeasure.real
          ({ω : PASample | ∃ s : ℕ, α * (paPhi f s / paPhi f n) ≤ (vertexDegree f s i ω : ℝ)} ∩
            {ω : PASample | arrivalTimeNat f i ω = n}) ≤
        C_f⁻¹ * Real.exp (-C_f * α) *
          paMeasure.real {ω : PASample | arrivalTimeNat f i ω = n} := by
  obtain ⟨C₀, -, hsum₀⟩ := hf.exists_freedman_paPhi_sum_bound
  set C_sum : ℝ := max 1 C₀; have hC_sum : 1 ≤ C_sum := le_max_left _ _
  have hsum : PhiTailBound f C_sum := fun m hm ↦ ⟨(hsum₀ m hm).1, (hsum₀ m hm).2.trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (hf.paPhi_pos m).le)⟩
  refine ⟨1 / (32 * C_sum), by positivity, fun {i n} hi hn {α} hα ↦ ?_⟩
  let E : Set PASample := {ω | arrivalTimeNat f i ω = n}
  by_cases hα4 : α ≤ 4
  · have hcf_ge : 1 ≤ (1 / (32 * C_sum))⁻¹ * Real.exp (-(1 / (32 * C_sum)) * α) := by
      have h1 : 1 / (32 * C_sum) ≤ 1 / 32 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have harg : -1 / 8 ≤ -(1 / (32 * C_sum)) * α := by nlinarith
      have hexp : 7 / 8 ≤ Real.exp (-(1 / (32 * C_sum)) * α) := by
        linarith [Real.add_one_le_exp (-(1 / (32 * C_sum)) * α)]
      have hinv : 32 ≤ (1 / (32 * C_sum))⁻¹ := by rw [one_div, inv_inv]; linarith
      nlinarith
    exact (measureReal_mono inter_subset_right).trans
      (le_mul_of_one_le_left measureReal_nonneg hcf_ge)
  · have hW := supermartingale_upperExpProc hf hi hn (lt_of_not_ge hα4) hC_sum
    have hpn := hf.paPhi_pos n; let L := α / paPhi f n; let θ := upperTheta f n C_sum
    let M := upperM f i n; let τ := upperHitTime f i n L; let l : ℝ := Real.exp (α / (32 * C_sum))
    refine ville_exp_bound hW (fun k ω ↦ by
        by_cases hω : ω ∈ E
        · rw [upperExpProc, Set.indicator_of_mem hω]; exact (Real.exp_pos _).le
        · rw [upperExpProc, Set.indicator_of_notMem hω])
      (paFiltration.le n _ (measurableSet_arrivalTimeNat_eq f i hn)) l 2 (Real.exp_pos _) ?_ ?_ ?_
    · rintro ω ⟨⟨s, hs_ge⟩, hωE⟩
      have hns : n ≤ s := by
        by_contra hlt; have hsn := not_le.mp hlt
        rcases s.eq_zero_or_pos with rfl | hs1
        · rcases eq_or_lt_of_le hn with rfl | hn2
          · have hvd : (vertexDegree f 0 i ω : ℝ) ≤ 2 := by
              exact_mod_cast (vertexDegree_le_two_mul_max f 0 i ω).trans_eq (by simp)
            rw [paPhi_zero, paPhi_one, div_self one_ne_zero, mul_one] at hs_ge; linarith
          · obtain ⟨hi2, -, -⟩ := (arrivalTimeNat_eq_iff_of_two_le f hn2 ω).mp hωE
            have h0 : vertexDegree f 0 i ω = 0 := by
              rw [vertexDegree_def, vertexCount_zero, ite_eq_right_iff.mpr fun hc ↦ by omega]
            rw [h0, Nat.cast_zero, paPhi_zero] at hs_ge
            linarith [mul_pos (by linarith : 0 < α) (one_div_pos.mpr hpn)]
        · have h0 : vertexDegree f s i ω = 0 := by
            rw [vertexDegree_def, ite_eq_right_iff.mpr fun hc ↦ by
              have := (arrivalTimeNat_le_iff f hi hs1 ω).mpr hc.2
              rw [show arrivalTimeNat f i ω = n from hωE] at this; omega]
          rw [h0, Nat.cast_zero] at hs_ge
          linarith [mul_pos (by linarith : 0 < α) (div_pos (hf.paPhi_pos s) hpn)]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hns
      have h_ex : ∃ j, 0 ≤ j ∧ M j ω ∈ Set.Ici L := ⟨m, Nat.zero_le m, by
        dsimp only [M, upperM, L]; rw [mem_Ici, le_div_iff₀ (hf.paPhi_pos _)]
        calc α / paPhi f n * paPhi f (n + m) = α * (paPhi f (n + m) / paPhi f n) := by ring
          _ ≤ (vertexDegree f (n + m) i ω : ℝ) := hs_ge⟩
      let k := (τ ω).untopA
      have hτ_ne : τ ω ≠ ⊤ := by
        dsimp only [τ, upperHitTime]; rw [ne_eq, hittingAfter_eq_top_iff]; push Not; exact h_ex
      have hMs_k : stoppedProcess M τ k ω = M k ω := by
        have hcoe : τ ω = (k : WithTop ℕ) := by
          dsimp only [k]; rw [WithTop.untopA_eq_untop hτ_ne]; exact (WithTop.coe_untop _ _).symm
        exact stoppedProcess_eq_of_le (i := k) hcoe.ge
      refine ⟨k, ?_⟩
      rw [upperExpProc, Set.indicator_of_mem hωE, show l = Real.exp (α / (32 * C_sum)) from rfl,
        Real.exp_le_exp]
      have hθ_ge : α / (16 * C_sum) ≤ θ * stoppedProcess M τ k ω := by
        rw [hMs_k]
        calc α / (16 * C_sum) = θ * L := by dsimp only [θ, upperTheta, L]; field_simp [hpn.ne']
          _ ≤ θ * M k ω := mul_le_mul_of_nonneg_left (hittingAfter_mem_set h_ex)
              (div_nonneg hpn.le (by linarith))
      have hA_le : upperA f n α C_sum k ≤ α / (128 * C_sum) :=
        (mul_le_mul_of_nonneg_left (sum_Ico_recip_le hf hsum hn k) (by positivity)).trans_eq
          (by dsimp only [upperTheta]; field_simp [hpn.ne', (by linarith : C_sum ≠ 0)]; ring)
      have h0 : 0 ≤ α / C_sum := div_nonneg (by linarith) (by linarith)
      dsimp only [θ, M, τ, L] at hθ_ge ⊢
      linarith [show α / (32 * C_sum) = 4 * (α / C_sum) / 128 by ring,
        show α / (16 * C_sum) = 8 * (α / C_sum) / 128 by ring,
        show α / (128 * C_sum) = (α / C_sum) / 128 by ring]
    · intro ω; by_cases hω : ω ∈ E
      · rw [upperExpProc, Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        simp only [upperA, Nat.add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
        have h0 : stoppedProcess M τ 0 ω = M 0 ω :=
          stoppedProcess_eq_of_le (i := 0) (le_hittingAfter (u := M) (s := Set.Ici L) (n := 0) ω)
        have hM0 : M 0 ω ≤ 2 / paPhi f n := by
          dsimp only [M, upperM]; rw [Nat.add_zero]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (vertexDegree_at_arrival f hn hω).2)
            hpn.le
        have hθ0 : θ * stoppedProcess M τ 0 ω ≤ 1 / 8 := by
          rw [h0]; calc θ * M 0 ω ≤ (paPhi f n / (16 * C_sum)) * (2 / paPhi f n) :=
              mul_le_mul_of_nonneg_left hM0 (div_nonneg hpn.le (by linarith))
            _ = 1 / (8 * C_sum) := by field_simp [hpn.ne']; ring
            _ ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        exact (Real.exp_le_exp.mpr hθ0).trans exp_eighth_le_two
      · rw [upperExpProc, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    · calc 2 * paMeasure.real E / l
          = 2 * Real.exp (-(1 / (32 * C_sum)) * α) * paMeasure.real E := by
            dsimp only [l]; rw [div_eq_mul_inv, ← Real.exp_neg,
              show -(α / (32 * C_sum)) = -(1 / (32 * C_sum)) * α by ring]; ring
        _ ≤ (1 / (32 * C_sum))⁻¹ * Real.exp (-(1 / (32 * C_sum)) * α) * paMeasure.real E := by
            have hinv : (2 : ℝ) ≤ (1 / (32 * C_sum))⁻¹ := by rw [one_div, inv_inv]; linarith
            gcongr

/-- Conditional upper-tail degree concentration ([ARV23] Lemma 5,
`\label{e:valesin_deg_upperbound}`): for `IsEdgeStepFun f`, there exists `C_f > 0` such that
for `1 ≤ i`, `1 ≤ n`, and `α > 1`,
`paMeasure[| {ω | arrivalTimeNat f i ω = n}].real
    {ω | ∃ s, α * (φ(s) / φ(n)) ≤ D_s(i)} ≤ C_f⁻¹ * Real.exp (-C_f * α)`. -/
theorem cond_exists_vertexDegree_ge_arrival {f : ℝ → ℝ} (hf : IsEdgeStepFun f) :
    ∃ C_f > 0, ∀ {i n : ℕ}, 1 ≤ i → 1 ≤ n → ∀ {α : ℝ}, 1 < α →
      paMeasure[| {ω : PASample | arrivalTimeNat f i ω = n}].real
          {ω : PASample | ∃ s : ℕ, α * (paPhi f s / paPhi f n) ≤ (vertexDegree f s i ω : ℝ)} ≤
        C_f⁻¹ * Real.exp (-C_f * α) := by
  obtain ⟨C_f, hC_pos, hbd⟩ := measureReal_exists_vertexDegree_ge_inter_arrival hf
  refine ⟨C_f, hC_pos, fun {i n} hi hn {α} hα ↦ ?_⟩
  let E : Set PASample := {ω | arrivalTimeNat f i ω = n}
  have hE : MeasurableSet E := paFiltration.le n _ (measurableSet_arrivalTimeNat_eq f i hn)
  rw [measureReal_def, cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, Set.inter_comm]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := paMeasure) (s := E)) with h0 | hpos
  · rw [← h0, inv_zero, zero_mul]; positivity
  · rw [inv_mul_le_iff₀ hpos, mul_comm (paMeasure.real E)]; exact hbd hi hn hα

end Papers.arxiv_2307_03732
