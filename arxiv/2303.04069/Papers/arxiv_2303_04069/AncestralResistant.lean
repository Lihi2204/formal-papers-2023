module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04069.AncestralCoupling

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompProd
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Ancestral Resistant Cells: Conditional Laws, Moments, and Appendix Lemmas A.1–A.2

Formalizes Proposition 3.1, Lemma 3.2, joint generation-time disintegrations, multi-ancestral
depth-sum expectations, and Appendix Lemmas A.1–A.2 of `arXiv:2303.04069v2` (`2023-03-07`) under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set ProbabilityTheory Asymptotics
open scoped ENNReal MeasureTheory Topology Asymptotics

private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq] at hg ⊢; exact (integral_map hmp.measurable.aemeasurable hg.1).symm

/-! ### 3. Holding-time independence, Proposition 3.1, and disintegrations -/

private lemma infinitePi_prod_map_fst_snd {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi fun i ↦ (μ i).prod (ν i)).map
        (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have hsymm : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map e.symm =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    let Φ (p : (ι → α) × (ι → β)) (i : s) : α × β := (p.1 i, p.2 i)
    have hmap : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map Φ =
        Measure.pi fun i : s ↦ (μ i).prod (ν i) := by
      rw [show Φ = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
          Prod.map (Finset.restrict s) (Finset.restrict s) by ext p i <;> rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
      exact (measurePreserving_arrowProdEquivProdArrow α β s _ _).symm.map_eq
    rw [Measure.map_apply e.symm.measurable (.pi s.countable_toSet fun i _ ↦ ht i),
      show e.symm ⁻¹' ((s : Set ι).pi t) = Φ ⁻¹' (Set.univ.pi fun i : s ↦ t i) by
        ext p; simp [e, Φ, MeasurableEquiv.arrowProdEquivProdArrow,
          Equiv.arrowProdEquivProdArrow],
      ← Measure.map_apply (by fun_prop) (.univ_pi fun i : s ↦ ht i), hmap, Measure.pi_pi]
    exact s.prod_coe_sort fun i ↦ ((μ i).prod (ν i)) (t i)
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]; simp

private abbrev topVertexMeasure (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) :
    Measure (Bool × (ℕ → Bool) × ℕ) :=
  (bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b₀ / (b₀ + d₀)))).prod
    ((Measure.infinitePi fun _ : ℕ ↦
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)).prod ν)

private lemma instProbTopVertex (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (topVertexMeasure b₀ d₀ γ_N ν) := by
  dsimp [topVertexMeasure]; infer_instance

private lemma instProbSplitExp (b₀ d₀ : ℝ) :
    IsProbabilityMeasure (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1) := by
  split_ifs with h <;> [exact isProbabilityMeasure_expMeasure h; infer_instance]

private abbrev sensSplit :=
  ⇑(MeasurableEquiv.arrowProdEquivProdArrow ℝ (Bool × (ℕ → Bool) × ℕ) (List ℕ))

private lemma measurable_sensSplit : Measurable sensSplit :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Bool × (ℕ → Bool) × ℕ) (List ℕ)).measurable

private lemma sensTreeMeasure_map_split (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (sensTreeMeasure b₀ d₀ γ_N ν).map sensSplit =
      (Measure.infinitePi fun _ : List ℕ ↦
          if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1).prod
        (Measure.infinitePi fun _ : List ℕ ↦ topVertexMeasure b₀ d₀ γ_N ν) := by
  have := instProbSplitExp b₀ d₀; have := instProbTopVertex b₀ d₀ γ_N ν
  rw [sensTreeMeasure_def]; simp_rw [sensVertexMeasure_def]; exact infinitePi_prod_map_fst_snd _ _

private abbrev sumTake (u : List ℕ) (h : List ℕ → ℝ) : ℝ :=
  ∑ k : Fin u.length, max 0 (h (u.take k.1))

private lemma measurable_sumTake (u : List ℕ) : Measurable (sumTake u) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.max (measurable_pi_apply _)

private lemma sumTake_append_singleton (v : List ℕ) (i : ℕ) (h : List ℕ → ℝ) :
    sumTake (v ++ [i]) h = sumTake v h + max 0 (h v) := by
  dsimp [sumTake]; rw [List.length_append, List.length_singleton, Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Fin.val_castSucc, List.take_append_of_le_length k.2.le]
  · simp

private lemma sensBirthTime_eq_sum_take (η : SensTreeConfig) (u : List ℕ) :
    sensBirthTime η u = sumTake u fun w ↦ (η w).1 := by
  induction u using List.reverseRecOn with
  | nil => simp [sumTake]
  | append_singleton v i ih =>
    rw [sensBirthTime_append, sensBirthTime_cons, sensBirthTime_nil, add_zero,
      sensHoldingTime_shift, List.append_nil, sensHoldingTime_def, ih, sumTake_append_singleton]

/-- Under `sensTreeMeasure`, the birth time `sensBirthTime · u` of any vertex `u` is independent
of the entire topological and mutation configuration `fun η w ↦ (η w).2`. -/
theorem indepFun_sensBirthTime_topProj (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (u : List ℕ) : IndepFun (fun η : SensTreeConfig ↦ sensBirthTime η u)
      (fun η : SensTreeConfig ↦ fun w ↦ (η w).2) (sensTreeMeasure b₀ d₀ γ_N ν) := by
  have := instProbSplitExp b₀ d₀; have := instProbTopVertex b₀ d₀ γ_N ν
  have hφ := measurable_sumTake u; have hmap := sensTreeMeasure_map_split b₀ d₀ γ_N ν
  have hm_top : Measurable (fun η : SensTreeConfig ↦ fun w ↦ (η w).2) :=
    measurable_pi_iff.mpr fun w ↦ measurable_snd.comp (measurable_pi_apply w)
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_sensBirthTime u).aemeasurable
      hm_top.aemeasurable,
    show (fun η : SensTreeConfig ↦ (sensBirthTime η u, fun w ↦ (η w).2)) =
      Prod.map (sumTake u) id ∘ sensSplit from
      funext fun η ↦ Prod.ext (sensBirthTime_eq_sum_take η u) rfl,
    ← Measure.map_map (hφ.prodMap measurable_id) measurable_sensSplit, hmap,
    ← Measure.map_prod_map _ _ hφ measurable_id, Measure.map_id,
    show (fun η : SensTreeConfig ↦ sensBirthTime η u) = (sumTake u ∘ Prod.fst) ∘ sensSplit from
      funext fun η ↦ sensBirthTime_eq_sum_take η u,
    ← Measure.map_map (hφ.comp measurable_fst) measurable_sensSplit, hmap,
    ← Measure.map_map hφ measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
    show (fun η : SensTreeConfig ↦ fun w ↦ (η w).2) = Prod.snd ∘ sensSplit from rfl,
    ← Measure.map_map measurable_snd measurable_sensSplit, hmap, Measure.map_snd_prod,
    measure_univ, one_smul]

private lemma expMeasure_map_max_zero {r : ℝ} (hr : 0 < r) :
    (expMeasure r).map (fun x : ℝ ↦ max 0 x) = expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  have hae : (fun x : ℝ ↦ max 0 x) =ᵐ[expMeasure r] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx; exact max_eq_right hx.le
  rw [Measure.map_congr hae, Measure.map_id]

private lemma infinitePi_expMeasure_map_sum_take {r : ℝ} (hr : 0 < r) {u : List ℕ}
    (hu : 1 ≤ u.length) :
    (Measure.infinitePi fun _ : List ℕ ↦ expMeasure r).map (sumTake u) =
      gammaMeasure (u.length : ℝ) r := by
  have := isProbabilityMeasure_expMeasure hr
  let μ := Measure.infinitePi fun _ : List ℕ ↦ expMeasure r
  induction u using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton v i ih =>
    rcases Nat.eq_zero_or_pos v.length with hv0 | hvpos
    · obtain rfl : v = [] := List.length_eq_zero_iff.mp hv0
      simp only [List.nil_append, List.length_singleton, Nat.cast_one]
      rw [show sumTake [i] = (fun x : ℝ ↦ max 0 x) ∘ (fun h : List ℕ → ℝ ↦ h []) by
          ext h; simp [sumTake], ← Measure.map_map (g := fun x : ℝ ↦ max 0 x)
          (measurable_const.max measurable_id) (measurable_pi_apply []),
        Measure.infinitePi_map_eval _ [], expMeasure_map_max_zero hr, expMeasure]
    · let S : Finset (List ℕ) := Finset.image (fun k : Fin v.length ↦ v.take k.1) Finset.univ
      have hdisj : Disjoint S {v} := Finset.disjoint_singleton_right.mpr fun hvS ↦ by
        rcases Finset.mem_image.mp hvS with ⟨k, _, hk⟩
        have := congrArg List.length hk; have := (List.length_take_le k.1 v).trans_lt k.2; omega
      let g₂ : (List ℕ → ℝ) → ℝ := fun h ↦ max 0 (h v)
      have hg₁ := measurable_sumTake v
      have hg₂ : Measurable g₂ := measurable_const.max (measurable_pi_apply v)
      have hind : IndepFun (sumTake v) g₂ μ := by
        have hfin := (iIndepFun_infinitePi (P := fun _ : List ℕ ↦ expMeasure r)
          fun _ ↦ measurable_id).indepFun_finset S {v} hdisj fun i ↦ measurable_pi_apply i
        let φ₁ : (S → ℝ) → ℝ := fun f ↦ ∑ k : Fin v.length,
          max 0 (f ⟨v.take k.1, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        let φ₂ : (({v} : Finset (List ℕ)) → ℝ) → ℝ :=
          fun f ↦ max 0 (f ⟨v, Finset.mem_singleton_self v⟩)
        have hφ₁ : Measurable φ₁ :=
          Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.max (measurable_pi_apply _)
        exact hfin.comp hφ₁ (measurable_const.max (measurable_pi_apply _) : Measurable φ₂)
      have hg₂_law : μ.map g₂ = gammaMeasure 1 r := by
        rw [show g₂ = (fun x : ℝ ↦ max 0 x) ∘ (fun h : List ℕ → ℝ ↦ h v) from rfl,
          ← Measure.map_map (g := fun x : ℝ ↦ max 0 x) (measurable_const.max measurable_id)
            (measurable_pi_apply v), Measure.infinitePi_map_eval _ v,
          expMeasure_map_max_zero hr, expMeasure]
      rw [show sumTake (v ++ [i]) = fun h ↦ sumTake v h + g₂ h from
          funext fun h ↦ sumTake_append_singleton v i h,
        show (fun h ↦ sumTake v h + g₂ h) = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
          (fun h ↦ (sumTake v h, g₂ h)) from rfl,
        ← Measure.map_map (g := fun p : ℝ × ℝ ↦ p.1 + p.2) (measurable_fst.add measurable_snd)
          (hg₁.prodMk hg₂), hind.map_prod_eq_prod_map_map hg₁.aemeasurable hg₂.aemeasurable]
      change (μ.map (sumTake v)) ∗ (μ.map g₂) = _
      rw [ih hvpos, hg₂_law, TauCeti.Probability.gammaMeasure_conv_gammaMeasure
          (Nat.cast_pos.mpr hvpos) one_pos hr, List.length_append, List.length_singleton,
        Nat.cast_add, Nat.cast_one]

/-- Under `sensTreeMeasure` with `0 < b₀ < d₀`, for every vertex `u` with `1 ≤ u.length`,
`sensBirthTime · u` has law `gammaMeasure (u.length : ℝ) (delta0 b₀ d₀)`. -/
theorem sensTreeMeasure_map_sensBirthTime {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (γ_N : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν] {u : List ℕ} (hu : 1 ≤ u.length) :
    (sensTreeMeasure b₀ d₀ γ_N ν).map (fun η ↦ sensBirthTime η u) =
      gammaMeasure (u.length : ℝ) (delta0 b₀ d₀) := by
  have hδ : 0 < b₀ + d₀ := by linarith
  have := instProbSplitExp b₀ d₀; have := instProbTopVertex b₀ d₀ γ_N ν
  have hmap := sensTreeMeasure_map_split b₀ d₀ γ_N ν; simp only [hδ, ↓reduceIte] at hmap
  rw [show (fun η : SensTreeConfig ↦ sensBirthTime η u) = (sumTake u ∘ Prod.fst) ∘ sensSplit from
      funext fun η ↦ sensBirthTime_eq_sum_take η u,
    ← Measure.map_map ((measurable_sumTake u).comp measurable_fst) measurable_sensSplit, hmap,
    ← Measure.map_map (measurable_sumTake u) measurable_fst, Measure.map_fst_prod, measure_univ,
    one_smul, delta0_apply]; exact infinitePi_expMeasure_map_sum_take hδ hu

private lemma sensAncestralCellMeasure_cond_gen_eq {b₀ d₀ γ_N : ℝ} (ν : Measure ℕ)
    (C : SensTreeConfig → Prop) (CGW : (List ℕ → ℕ) × (List ℕ → Bool) → Prop)
    (hmp : MeasurePreserving
      (fun z : (SensTreeConfig × List ℕ) × (List ℕ → Bool) ↦ (cellToMarkedTree z.1.1 z.2, z.1.2))
      (((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | C p.1}]).prod
        (auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)))
      ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N)
        (leafMarkProb b₀ d₀ γ_N))[|{x | CGW x.1 ∧ x.1.1 [] = 2}])) (g : ℕ) :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | C p.1}]).real {p | ancestralGen p = g} =
      ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N)
        (leafMarkProb b₀ d₀ γ_N))[|{x | CGW x.1 ∧ x.1.1 [] = 2}]).real {x | x.2.length = g} := by
  have hm_len : MeasurableSet {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | x.2.length = g} :=
    ((measurable_of_countable List.length).comp measurable_snd) (.singleton g)
  rw [Measure.real, Measure.real]; congr 1; symm
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable hm_len,
    show cellToMarkedPair ⁻¹' {x | x.2.length = g} = {p | ancestralGen p = g} ×ˢ univ by
      ext ⟨⟨_, _⟩, _⟩; simp [ancestralGen_apply], Measure.prod_prod, measure_univ, mul_one]

/-- Proposition 3.1(i) (`\label{th:ancestralresistant}`, `main.tex:225-228`): conditioned on
`ancestralEvent 1`, `ancestralGen` is `Geometric(genParam b₀ d₀ γ_N)` on `g ≥ 1`. -/
theorem prop_ancestralResistant_gen {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ioo (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] {g : ℕ} (hg : 1 ≤ g) :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | p.1 ∈ ancestralEvent 1}]).real
        {p | ancestralGen p = g} =
      genParam b₀ d₀ γ_N * (1 - genParam b₀ d₀ γ_N) ^ (g - 1) := by
  rw [sensAncestralCellMeasure_cond_gen_eq ν (fun η ↦ η ∈ ancestralEvent 1)
      (fun ωm ↦ markedLeafCount ωm = 1)
      (sensAncestralCellMeasure_cond_ancestralEvent_one_map hb₀ hd₀ ⟨hγ.1.le, hγ.2⟩ ν) g,
    markedBinaryGWMarkedLeafMeasure_cond_markedLeafCount_eq_one_and_nil_eq_two_depth
      (divProb_mem_Ioo hb₀ hd₀ ⟨hγ.1.le, hγ.2⟩) (leafMarkProb_bounds hb₀ hd₀ hγ) hg,
    markedGenParam_def, ← genParam_apply]

/-- At `g = 0`, `ancestralGen = 0` has conditional probability `0` on `ancestralEvent 1`. -/
theorem prop_ancestralResistant_gen_zero {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | p.1 ∈ ancestralEvent 1}]).real
        {p | ancestralGen p = 0} = 0 := by
  have hpN := divProb_mem_Ioo hb₀ hd₀ hγ
  rw [sensAncestralCellMeasure_cond_gen_eq ν (fun η ↦ η ∈ ancestralEvent 1)
      (fun ωm ↦ markedLeafCount ωm = 1)
      (sensAncestralCellMeasure_cond_ancestralEvent_one_map hb₀ hd₀ hγ ν) 0,
    markedBinaryGWMarkedLeafMeasure_cond_markedLeafCount_eq_one_and_nil_eq_two_depth_zero
      ⟨hpN.1.le, hpN.2⟩]

/-- Conditional distribution of `ancestralGen = g` (`g ≥ 1`) given at least one ancestral
resistant cell `1 ≤ ancestralResistantCount` (repaired Lemma A.3 generation law). -/
theorem sensTreeMeasure_real_ancestralEvent_one_le_gen {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Ioo (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {g : ℕ} (hg : 1 ≤ g) :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}]).real
        {p | ancestralGen p = g} =
      (2 ^ g / (divProb b₀ d₀ γ_N ^ 2 - conjDivProb b₀ d₀ γ_N ^ 2)) *
        ((divProb b₀ d₀ γ_N ^ (g + 1) - conjDivProb b₀ d₀ γ_N ^ (g + 1)) / ((g + 1 : ℕ) : ℝ) -
          2 * (divProb b₀ d₀ γ_N ^ (g + 2) - conjDivProb b₀ d₀ γ_N ^ (g + 2)) /
            ((g + 2 : ℕ) : ℝ)) := by
  have hβN := leafMarkProb_bounds hb₀ hd₀ hγ
  rw [sensAncestralCellMeasure_cond_gen_eq ν (fun η ↦ 1 ≤ ancestralResistantCount η)
      (fun ωm ↦ 1 ≤ markedLeafCount ωm)
      (sensAncestralCellMeasure_cond_one_le_map hb₀ hd₀ ⟨hγ.1.le, hγ.2⟩ ν) g,
    markedBinaryGWMarkedLeafMeasure_cond_one_le_and_nil_eq_two_depth
      (divProb_mem_Ioo hb₀ hd₀ ⟨hγ.1.le, hγ.2⟩) ⟨hβN.1, hβN.2.le⟩ hg]
  simp [conjBinaryProb_def, conjDivProb_def, genParam_def]

/-- At `g = 0`, `ancestralGen = 0` has conditional probability `0` on
`1 ≤ ancestralResistantCount`. -/
theorem sensTreeMeasure_real_ancestralEvent_one_le_gen_zero {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}]).real
        {p | ancestralGen p = 0} = 0 := by
  have hpN := divProb_mem_Ioo hb₀ hd₀ hγ
  rw [sensAncestralCellMeasure_cond_gen_eq ν (fun η ↦ 1 ≤ ancestralResistantCount η)
      (fun ωm ↦ 1 ≤ markedLeafCount ωm) (sensAncestralCellMeasure_cond_one_le_map hb₀ hd₀ hγ ν) 0,
    markedBinaryGWMarkedLeafMeasure_cond_one_le_and_nil_eq_two_depth_zero ⟨hpN.1.le, hpN.2⟩]

private def topToSens (t : List ℕ → Bool × (ℕ → Bool) × ℕ) : SensTreeConfig := fun w ↦ (0, t w)

private lemma measurable_topToSens : Measurable topToSens :=
  measurable_pi_iff.mpr fun w ↦ measurable_const.prodMk (measurable_pi_apply w)

private lemma sensAlive_topToSens (η : SensTreeConfig) (u : List ℕ) :
    sensAlive (topToSens (fun w ↦ (η w).2)) u = sensAlive η u := by
  induction u generalizing η with
  | nil => simp
  | cons i w ih =>
    have hs : sensShift [i] (topToSens fun w ↦ (η w).2) =
        topToSens fun w ↦ ((sensShift [i] η) w).2 := by
      ext u <;> simp [topToSens, sensShift_apply]
    simp only [sensAlive_cons, topToSens, hs, ih]

private lemma ancestralResistant_topToSens (η : SensTreeConfig) (u : List ℕ) :
    ancestralResistant (topToSens (fun w ↦ (η w).2)) u = ancestralResistant η u := by
  cases u with
  | nil => simp
  | cons i w => rw [← List.dropLast_append_getLast (List.cons_ne_nil i w),
      ancestralResistant_append_singleton, ancestralResistant_append_singleton,
      sensAlive_topToSens]; rfl

private lemma lintegral_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y μ) : (∫⁻ ω, X ω * Y ω ∂μ) = (∫⁻ ω, X ω ∂μ) * ∫⁻ ω, Y ω ∂μ := by
  have h1 (x : ℝ≥0∞) : ∫⁻ y : ℝ≥0∞, x * y ∂(μ.map Y) = x * ∫⁻ y, y ∂(μ.map Y) :=
    lintegral_const_mul x measurable_id
  rw [show (∫⁻ ω, X ω * Y ω ∂μ) = ∫⁻ p : ℝ≥0∞ × ℝ≥0∞, p.1 * p.2 ∂(μ.map fun ω ↦ (X ω, Y ω))
      from (lintegral_map (measurable_fst.mul measurable_snd) (hX.prodMk hY)).symm,
    h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    lintegral_prod (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1 * p.2)
      (measurable_fst.mul measurable_snd).aemeasurable]
  simp_rw [h1]
  rw [lintegral_mul_const _ (measurable_id' : Measurable fun x : ℝ≥0∞ ↦ x),
    ← lintegral_map (measurable_id' : Measurable fun x : ℝ≥0∞ ↦ x) hX,
    ← lintegral_map (measurable_id' : Measurable fun y : ℝ≥0∞ ↦ y) hY]

private lemma ancestralEvent_one_real_eq_zero {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (sensTreeMeasure b₀ d₀ 0 ν).real (ancestralEvent 1) = 0 := by
  have hγ : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  rw [sensTreeMeasure_real_ancestralEvent_eq hb₀ hd₀ hγ ν le_rfl,
    markedBinaryGWMeasure_real_markedLeafCount_eq_one_and_nil_eq_two
      (divProb_mem_Ioo hb₀ hd₀ hγ) (leafMarkProb_mem_Icc hb₀ hd₀ hγ)]; simp [leafMarkProb_apply]

private lemma fst_ancestralEvent_one (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    sensAncestralCellMeasure b₀ d₀ γ_N ν {p | p.1 ∈ ancestralEvent 1} =
      sensTreeMeasure b₀ d₀ γ_N ν (ancestralEvent 1) := by
  rw [show {p : SensTreeConfig × List ℕ | p.1 ∈ ancestralEvent 1} = Prod.fst ⁻¹' ancestralEvent 1
      from rfl, ← Measure.map_apply measurable_fst (measurableSet_ancestralEvent 1),
    (measurePreserving_fst_sensAncestralCellMeasure b₀ d₀ γ_N ν).map_eq]

private lemma ancestralEvent_one_ne_zero {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ioo (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    sensAncestralCellMeasure b₀ d₀ γ_N ν {p | p.1 ∈ ancestralEvent 1} ≠ 0 := by
  intro h0; have hβN := leafMarkProb_bounds hb₀ hd₀ hγ; have hx := genParam_bounds hb₀ hd₀ hγ
  have hpos : 0 < (sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent 1) := by
    rw [sensTreeMeasure_real_ancestralEvent_eq hb₀ hd₀ ⟨hγ.1.le, hγ.2⟩ ν le_rfl,
      markedBinaryGWMeasure_real_markedLeafCount_eq_one_and_nil_eq_two
        (divProb_mem_Ioo hb₀ hd₀ ⟨hγ.1.le, hγ.2⟩) ⟨hβN.1.le, hβN.2.le⟩,
      leafMarkProb_mul_one_sub_divProb hb₀ hd₀ hγ, markedGenParam_def, ← genParam_apply]
    exact mul_pos (div_pos one_pos (sub_pos.mpr hγ.2))
      (div_pos (mul_pos hγ.1 (sub_pos.mpr hx.2)) hx.1)
  rw [fst_ancestralEvent_one] at h0; rw [Measure.real, h0, ENNReal.toReal_zero] at hpos
  exact hpos.false

/-- Joint generation-and-time disintegration on `ancestralEvent 1` for Wave C SFS analyses. -/
theorem setLIntegral_ancestralEvent_one_gen_time {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {F : ℕ → ℝ → ℝ≥0∞} (hF : ∀ g : ℕ, Measurable (F g)) :
    ∫⁻ p in {p | p.1 ∈ ancestralEvent 1}, F (ancestralGen p) (ancestralTime p)
        ∂sensAncestralCellMeasure b₀ d₀ γ_N ν =
      ENNReal.ofReal ((sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent 1)) *
        ∑' g : ℕ, if 1 ≤ g then
          ENNReal.ofReal (genParam b₀ d₀ γ_N * (1 - genParam b₀ d₀ γ_N) ^ (g - 1)) *
            ∫⁻ s : ℝ, F g s ∂gammaMeasure (g : ℝ) (delta0 b₀ d₀) else 0 := by
  let S := sensTreeMeasure b₀ d₀ γ_N ν; let P := sensAncestralCellMeasure b₀ d₀ γ_N ν
  let δ := delta0 b₀ d₀; let E : Set SensTreeConfig := ancestralEvent 1
  have hP_ev := fst_ancestralEvent_one b₀ d₀ γ_N ν
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ0
  · have hr := ancestralEvent_one_real_eq_zero hb₀ hd₀ ν
    rw [hr, ENNReal.ofReal_zero, zero_mul]
    exact setLIntegral_measure_zero _ _ (by
      rw [hP_ev, ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top _ _)])
  · have hγ_oo : γ_N ∈ Ioo 0 1 := ⟨hγ0, hγ.2⟩
    have hm_top : Measurable (fun η : SensTreeConfig ↦ fun w ↦ (η w).2) :=
      measurable_pi_iff.mpr fun w ↦ measurable_snd.comp (measurable_pi_apply w)
    let E₀ := {t | ancestralResistantCount (topToSens t) = 1}
    have hE₀ : MeasurableSet E₀ :=
      (measurable_ancestralResistantCount.comp measurable_topToSens) (.singleton 1)
    have har_top (η : SensTreeConfig) :
        ancestralResistantCount (topToSens fun w ↦ (η w).2) = ancestralResistantCount η := by
      simp only [ancestralResistantCount_apply]; congr 1; ext u
      simp [mem_ancestralResistantSet_iff, ancestralResistant_topToSens]
    have hE_eq : (fun η : SensTreeConfig ↦ fun w ↦ (η w).2) ⁻¹' E₀ = E := by
      ext η; simp only [mem_preimage, mem_ofPred_eq, E, ancestralEvent_def, E₀, har_top]
    have hE : MeasurableSet E := measurableSet_ancestralEvent 1
    have hker_top (η : SensTreeConfig) :
        ancestralCellKernel (topToSens fun w ↦ (η w).2) = ancestralCellKernel η := by
      have hb : sensBranchSet (topToSens fun w ↦ (η w).2) = sensBranchSet η := by
        ext u; simp [mem_sensBranchSet_iff, sensOrAncAlive_iff, sensAlive_topToSens,
          ancestralResistant_topToSens]
      have ha : ancestralResistantSet (topToSens fun w ↦ (η w).2) = ancestralResistantSet η := by
        ext u; simp [mem_ancestralResistantSet_iff, ancestralResistant_topToSens]
      rw [ancestralCellKernel_apply, ancestralCellKernel_apply]
      by_cases h : (sensBranchSet η).Finite ∧ (ancestralResistantSet η).Nonempty <;>
        simp [h, hb, ha]
    have hstep1 (η : SensTreeConfig) : (∫⁻ u : List ℕ, (E ×ˢ univ).indicator
        (fun p ↦ F (ancestralGen p) (ancestralTime p)) (η, u) ∂ancestralCellKernel η) =
        ∑' u : List ℕ, E.indicator (fun η' ↦ ancestralCellKernel η' {u}) η *
          F u.length (sensBirthTime η u) := by
      rw [lintegral_countable']; exact tsum_congr fun u ↦ by
        by_cases hη : η ∈ E <;> simp [hη, ancestralGen_apply, ancestralTime_apply, mul_comm]
    have hm_u (u : List ℕ) : Measurable fun η : SensTreeConfig ↦
        E.indicator (fun η' ↦ ancestralCellKernel η' {u}) η * F u.length (sensBirthTime η u) :=
      ((Kernel.measurable_coe ancestralCellKernel .of_discrete).indicator hE).mul
        ((hF u.length).comp (measurable_sensBirthTime u))
    have hterm (u : List ℕ) : (∫⁻ η : SensTreeConfig, E.indicator
        (fun η' ↦ ancestralCellKernel η' {u}) η * F u.length (sensBirthTime η u) ∂S) =
        if 1 ≤ u.length then P {p | p.1 ∈ E ∧ p.2 = u} *
          ∫⁻ s : ℝ, F u.length s ∂gammaMeasure (u.length : ℝ) δ else 0 := by
      cases u with
      | nil =>
        simp only [List.length_nil]; refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_finite_sensBranchSet hb₀ hd₀ hγ ν] with η hfin
        by_cases hη : η ∈ E
        · have hne : (ancestralResistantSet η).Nonempty := by
            rw [← Set.ncard_pos (hfin.subset (ancestralResistantSet_subset_sensBranchSet η)),
              ← ancestralResistantCount_apply, mem_ancestralEvent_iff.mp hη]; exact zero_lt_one
          have hm : η ∈ {η' | (sensBranchSet η').Finite ∧ (ancestralResistantSet η').Nonempty} :=
            ⟨hfin, hne⟩
          have hnil : ancestralCellKernel η {[]} = 0 := by
            rw [ancestralCellKernel_apply, add_apply, Set.indicator_of_mem hm,
              Set.indicator_of_notMem (notMem_compl_iff.mpr hm), zero_apply, add_zero, uniformOn,
              ProbabilityTheory.cond_apply .of_discrete,
              Set.inter_singleton_eq_empty.mpr (by simp [mem_ancestralResistantSet_iff]),
              measure_empty, mul_zero]
          change E.indicator (fun η' ↦ ancestralCellKernel η' {[]}) η *
            F ([] : List ℕ).length (sensBirthTime η []) = 0
          rw [Set.indicator_of_mem hη, hnil, zero_mul]
        · simp [hη]
      | cons i w =>
        have hu : 1 ≤ (i :: w).length := by simp
        let gT : (List ℕ → Bool × (ℕ → Bool) × ℕ) → ℝ≥0∞ :=
          E₀.indicator fun t ↦ ancestralCellKernel (topToSens t) {i :: w}
        have hgT : Measurable gT := ((Kernel.measurable_coe ancestralCellKernel .of_discrete).comp
          measurable_topToSens).indicator hE₀
        have htop (η : SensTreeConfig) :
            E.indicator (fun η' ↦ ancestralCellKernel η' {i :: w}) η = gT fun w ↦ (η w).2 := by
          rw [← hE_eq]; by_cases hη : (fun w ↦ (η w).2) ∈ E₀ <;> simp [gT, hη, hker_top]
        have hm1 : Measurable fun η : SensTreeConfig ↦ gT fun w ↦ (η w).2 := hgT.comp hm_top
        have hm2 : Measurable fun η : SensTreeConfig ↦
            F (i :: w).length (sensBirthTime η (i :: w)) := (hF _).comp (measurable_sensBirthTime _)
        simp only [hu, ↓reduceIte]; simp_rw [htop]
        rw [lintegral_mul_of_indepFun hm1 hm2
          ((indepFun_sensBirthTime_topProj b₀ d₀ γ_N ν (i :: w)).symm.comp hgT (hF _))]
        simp_rw [← htop]; dsimp only [S, P, δ]
        rw [← lintegral_map (hF _) (measurable_sensBirthTime _),
          sensTreeMeasure_map_sensBirthTime hb₀ hd₀ γ_N ν hu]
        congr 1; rw [show {p : SensTreeConfig × List ℕ | p.1 ∈ E ∧ p.2 = i :: w} =
            E ×ˢ ({i :: w} : Set (List ℕ)) by ext ⟨_, _⟩; simp, sensAncestralCellMeasure_def,
          Measure.compProd_apply_prod hE .of_discrete, lintegral_indicator hE]
    rw [show {p : SensTreeConfig × List ℕ | p.1 ∈ E} = E ×ˢ univ by ext ⟨_, _⟩; simp,
      ← lintegral_indicator (hE.prod .univ)]
    conv_lhs => rw [sensAncestralCellMeasure_def, Measure.lintegral_compProd
      ((measurable_countable_comp measurable_ancestralGen measurable_ancestralTime hF).indicator
        (hE.prod .univ))]
    simp_rw [hstep1]; rw [lintegral_tsum fun u ↦ (hm_u u).aemeasurable, tsum_congr hterm,
      ← tsum_fiberwise (fun u : List ℕ ↦ if 1 ≤ u.length then
        P {p | p.1 ∈ E ∧ p.2 = u} * ∫⁻ s, F u.length s ∂gammaMeasure (u.length : ℝ) δ else 0)
        List.length, tsum_congr fun g ↦ ?_, ENNReal.tsum_mul_left]
    by_cases hg : 1 ≤ g
    · simp only [hg, ↓reduceIte]
      let seg (u : ↑(List.length ⁻¹' {g})) := {p : SensTreeConfig × List ℕ | p.1 ∈ E ∧ p.2 = u.1}
      have hP_g : P {p | p.1 ∈ E ∧ ancestralGen p = g} = ∑' u, P (seg u) := by
        rw [show {p : SensTreeConfig × List ℕ | p.1 ∈ E ∧ ancestralGen p = g} = ⋃ u, seg u by
            ext ⟨_, u⟩; simp [seg, ancestralGen_apply],
          measure_iUnion (f := seg) (fun _ _ h ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
            h (Subtype.ext (h1.2.symm.trans h2.2)))
            fun (u : ↑(List.length ⁻¹' {g})) ↦
              (hE.preimage measurable_fst).inter (measurable_snd (.singleton u.1))]
      have hcond : P {p | p.1 ∈ E ∧ ancestralGen p = g} =
          S E * (P[|{p | p.1 ∈ E}]) {p | ancestralGen p = g} := by
        rw [show {p : SensTreeConfig × List ℕ | p.1 ∈ E ∧ ancestralGen p = g} =
            {p | p.1 ∈ E} ∩ {p | ancestralGen p = g} from rfl, ← hP_ev,
          ProbabilityTheory.cond_apply (s := {p : SensTreeConfig × List ℕ | p.1 ∈ E})
            (hE.preimage measurable_fst) (μ := P) {p | ancestralGen p = g}, ← mul_assoc,
          ENNReal.mul_inv_cancel (ancestralEvent_one_ne_zero hb₀ hd₀ hγ_oo ν)
            (measure_ne_top _ _), one_mul]
      have hgen : (P[|{p | p.1 ∈ E}]) {p | ancestralGen p = g} =
          ENNReal.ofReal (genParam b₀ d₀ γ_N * (1 - genParam b₀ d₀ γ_N) ^ (g - 1)) := by
        rw [← prop_ancestralResistant_gen hb₀ hd₀ hγ_oo ν hg, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [tsum_congr fun u ↦ show (if 1 ≤ u.1.length then P {p | p.1 ∈ E ∧ p.2 = u.1} *
          ∫⁻ s, F u.1.length s ∂gammaMeasure (u.1.length : ℝ) δ else 0) =
          P (seg u) * ∫⁻ s, F g s ∂gammaMeasure (g : ℝ) δ by
          have hu : u.1.length = g := u.2; simp [seg, hu, hg],
        ENNReal.tsum_mul_right, ← hP_g, hcond, hgen, ← mul_assoc, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · simp only [hg, ↓reduceIte, mul_zero]; exact tsum_eq_zero_iff.mpr fun u ↦ by
        have hu : u.1.length = g := u.2; simp [hu, hg]

private lemma tsum_gammaPDF_geometric_eq_exponentialPDF {δ x s : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∑' g : ℕ, if 1 ≤ g then
        ENNReal.ofReal (x * (1 - x) ^ (g - 1)) * gammaPDF (g : ℝ) δ s else 0) =
      exponentialPDF (δ * x) s := by
  by_cases hs : 0 ≤ s
  · have hx0 := hx.1.le; have hx1 := (sub_pos.mpr hx.2).le
    have heq (k : ℕ) : ENNReal.ofReal (x * (1 - x) ^ k) * gammaPDF ((k + 1 : ℕ) : ℝ) δ s =
        ENNReal.ofReal (δ * x * Real.exp (-(δ * s)) * (((1 - x) * δ * s) ^ k / k.factorial)) := by
      rw [gammaPDF, TauCeti.Probability.gammaPDFReal_nat_eq (by omega) hs, Nat.add_sub_cancel,
        ← ENNReal.ofReal_mul (mul_nonneg hx0 (pow_nonneg hx1 _))]
      congr 1; rw [pow_succ', mul_pow, mul_pow]; ring
    have hexp := NormedSpace.expSeries_div_hasSum_exp ((1 - x) * δ * s)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have hsum := hexp.mul_left (δ * x * Real.exp (-(δ * s)))
    have h0 : (if (1 : ℕ) ≤ 0 then ENNReal.ofReal (x * (1 - x) ^ (0 - 1)) *
        gammaPDF ((0 : ℕ) : ℝ) δ s else 0) = 0 := by simp
    have hsucc (k : ℕ) : (if 1 ≤ k + 1 then ENNReal.ofReal (x * (1 - x) ^ (k + 1 - 1)) *
        gammaPDF ((k + 1 : ℕ) : ℝ) δ s else 0) =
        ENNReal.ofReal (x * (1 - x) ^ k) * gammaPDF ((k + 1 : ℕ) : ℝ) δ s := by simp
    rw [tsum_eq_zero_add' CompleteLattice.summable, h0, zero_add, tsum_congr hsucc,
      tsum_congr heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable,
      hsum.tsum_eq, mul_assoc (δ * x), ← Real.exp_add,
      show -(δ * s) + (1 - x) * δ * s = -(δ * x * s) by ring, exponentialPDF_of_nonneg hs]
  · rw [exponentialPDF_of_neg (not_le.mp hs)]; exact tsum_eq_zero_iff.mpr fun g ↦ by
      split_ifs <;> [rw [gammaPDF_of_neg (not_le.mp hs), mul_zero]; rfl]

/-- Marginal time disintegration on `ancestralEvent 1` for `F (ancestralTime p)`. -/
theorem setLIntegral_ancestralEvent_one_time {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in {p | p.1 ∈ ancestralEvent 1}, F (ancestralTime p)
        ∂sensAncestralCellMeasure b₀ d₀ γ_N ν =
      ENNReal.ofReal ((sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent 1)) *
        ∫⁻ s : ℝ, F s ∂expMeasure (delta0 b₀ d₀ * genParam b₀ d₀ γ_N) := by
  rw [setLIntegral_ancestralEvent_one_gen_time hb₀ hd₀ hγ ν fun _ ↦ hF]
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ0
  · rw [ancestralEvent_one_real_eq_zero hb₀ hd₀ ν, ENNReal.ofReal_zero, zero_mul, zero_mul]
  · have hδ := delta0_pos hb₀ hd₀; have hx := genParam_bounds hb₀ hd₀ ⟨hγ0, hγ.2⟩
    congr 1; let x := genParam b₀ d₀ γ_N; let δ := delta0 b₀ d₀
    let a (g : ℕ) := ENNReal.ofReal (x * (1 - x) ^ (g - 1))
    have hterm (g : ℕ) : (if 1 ≤ g then a g * ∫⁻ s : ℝ, F s ∂gammaMeasure (g : ℝ) δ else 0) =
        ∫⁻ s : ℝ, (if 1 ≤ g then a g * gammaPDF (g : ℝ) δ s else 0) * F s ∂volume := by
      split_ifs with hg
      · rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume
          (TauCeti.Probability.measurable_gammaPDF _ _) hF]
        exact (lintegral_const_mul _ ((TauCeti.Probability.measurable_gammaPDF _ _).mul hF)
          ).symm.trans (lintegral_congr fun _ ↦ (mul_assoc _ _ _).symm)
      · simp
    have hm_t (g : ℕ) :
        Measurable fun s : ℝ ↦ (if 1 ≤ g then a g * gammaPDF (g : ℝ) δ s else 0) * F s := by
      split_ifs with hg
      · exact (measurable_const.mul (TauCeti.Probability.measurable_gammaPDF _ _)).mul hF
      · simp
    rw [tsum_congr hterm, ← lintegral_tsum fun g ↦ (hm_t g).aemeasurable]
    simp_rw [fun s ↦ show (∑' g : ℕ, (if 1 ≤ g then a g * gammaPDF (g : ℝ) δ s else 0) * F s) =
        exponentialPDF (δ * x) s * F s by
      rw [ENNReal.tsum_mul_right]; exact congrArg (· * F s)
        (tsum_gammaPDF_geometric_eq_exponentialPDF hδ hx)]
    dsimp [x, δ]; rw [TauCeti.Probability.expMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul volume (show Measurable (exponentialPDF _) from
        (measurable_exponentialPDFReal _).ennreal_ofReal) hF]; rfl

/-- Proposition 3.1(ii) (`\label{th:ancestralresistant}`, `main.tex:230-234`):
conditioned on `ancestralEvent 1`, `ancestralTime` follows
`expMeasure (delta0 b₀ d₀ * genParam b₀ d₀ γ_N)`. -/
theorem prop_ancestralResistant_time {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ioo (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | p.1 ∈ ancestralEvent 1}]).map ancestralTime =
      expMeasure (delta0 b₀ d₀ * genParam b₀ d₀ γ_N) := by
  let S := sensTreeMeasure b₀ d₀ γ_N ν; let P_anc := sensAncestralCellMeasure b₀ d₀ γ_N ν
  ext T hT
  have hinter : P_anc ({p | p.1 ∈ ancestralEvent 1} ∩ ancestralTime ⁻¹' T) =
      ∫⁻ p in {p | p.1 ∈ ancestralEvent 1}, T.indicator (fun _ ↦ 1) (ancestralTime p) ∂P_anc := by
    rw [Set.inter_comm, ← Measure.restrict_apply (measurable_ancestralTime hT),
      ← lintegral_indicator_one (measurable_ancestralTime hT)]; rfl
  have hm_ev : MeasurableSet {p : SensTreeConfig × List ℕ | p.1 ∈ ancestralEvent 1} :=
    (measurableSet_ancestralEvent 1).preimage measurable_fst
  rw [Measure.map_apply measurable_ancestralTime hT, ProbabilityTheory.cond_apply hm_ev,
    hinter, setLIntegral_ancestralEvent_one_time (F := T.indicator (fun _ ↦ 1)) hb₀ hd₀
      ⟨hγ.1.le, hγ.2⟩ ν (measurable_const.indicator hT),
    lintegral_indicator hT, setLIntegral_const, one_mul,
    show ENNReal.ofReal (S.real (ancestralEvent 1)) = P_anc {p | p.1 ∈ ancestralEvent 1} by
      rw [fst_ancestralEvent_one, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)],
    ← mul_assoc, ENNReal.inv_mul_cancel (ancestralEvent_one_ne_zero hb₀ hd₀ hγ ν)
      (measure_ne_top _ _), one_mul]

/-- Explicit Lebesgue density `withDensity` representation for Proposition 3.1(ii). -/
theorem prop_ancestralResistant_time_withDensity {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ioo (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | p.1 ∈ ancestralEvent 1}]).map ancestralTime =
      volume.withDensity fun s : ℝ ↦ ENNReal.ofReal (if 0 ≤ s then
        delta0 b₀ d₀ * genParam b₀ d₀ γ_N * Real.exp (-(s * (delta0 b₀ d₀ * genParam b₀ d₀ γ_N)))
      else 0) := by
  rw [prop_ancestralResistant_time hb₀ hd₀ hγ ν, TauCeti.Probability.expMeasure_eq_withDensity]
  congr 1; ext s; rw [exponentialPDF_eq]; ring_nf

private lemma hasLaw_ancestralTime_cond {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ioo (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    HasLaw ancestralTime (gammaMeasure 1 (delta0 b₀ d₀ * genParam b₀ d₀ γ_N))
      ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | p.1 ∈ ancestralEvent 1}]) :=
  ⟨measurable_ancestralTime.aemeasurable,
    by rw [← expMeasure]; exact prop_ancestralResistant_time hb₀ hd₀ hγ ν⟩

/-- Under conditioning on `ancestralEvent 1`, `ancestralTime` has a Lebesgue PDF. -/
theorem hasPDF_ancestralTime_cond_ancestralEvent_one {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Ioo (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    HasPDF ancestralTime
      ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | p.1 ∈ ancestralEvent 1}]) volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_gammaMeasure (hasLaw_ancestralTime_cond hb₀ hd₀ hγ ν)

/-- Proposition 3.1(ii) (`\label{eqfT}`, `main.tex:231-233`): almost-everywhere equality of the
Lebesgue PDF `pdf ancestralTime` with `δ₀ x_N exp(-s δ₀ x_N)` on `s ≥ 0`. -/
theorem prop_ancestralResistant_time_density {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ioo (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    pdf ancestralTime ((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | p.1 ∈ ancestralEvent 1}])
        volume =ᵐ[volume]
      fun s : ℝ ↦ ENNReal.ofReal (if 0 ≤ s then
        delta0 b₀ d₀ * genParam b₀ d₀ γ_N * Real.exp (-(s * (delta0 b₀ d₀ * genParam b₀ d₀ γ_N)))
      else 0) := by
  filter_upwards [TauCeti.Probability.pdf_eq_gammaPDF_of_hasLaw_gammaMeasure
    (hasLaw_ancestralTime_cond hb₀ hd₀ hγ ν)] with s hs
  rw [hs, gammaPDF_eq]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]; ring_nf

/-- Single-ancestral sum-to-kernel bridge (`finsum` form): on `ancestralEvent 1`, integrating
`∑ᶠ u, (ancestralResistantSet η).indicator (fun u ↦ f u (sensBirthTime η u)) u` equals
integrating `f p.2 (ancestralTime p)` under `sensAncestralCellMeasure`. -/
theorem setLIntegral_ancestralResistant_single {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {f : List ℕ → ℝ → ℝ≥0∞} (hf : ∀ u, Measurable (f u)) :
    (∫⁻ η in ancestralEvent 1,
        ∑ᶠ u : List ℕ, (ancestralResistantSet η).indicator (fun u ↦ f u (sensBirthTime η u)) u
        ∂sensTreeMeasure b₀ d₀ γ_N ν) =
      ∫⁻ p in {p | p.1 ∈ ancestralEvent 1}, f p.2 (ancestralTime p)
        ∂sensAncestralCellMeasure b₀ d₀ γ_N ν := by
  have hm_f := measurable_countable_comp measurable_snd measurable_ancestralTime hf
  have hE := measurableSet_ancestralEvent 1
  rw [show {p : SensTreeConfig × List ℕ | p.1 ∈ ancestralEvent 1} = ancestralEvent 1 ×ˢ univ by
      ext ⟨_, _⟩; simp, ← lintegral_indicator (hE.prod .univ), sensAncestralCellMeasure_def,
    Measure.lintegral_compProd (hm_f.indicator (hE.prod .univ)), ← lintegral_indicator hE]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_finite_sensBranchSet hb₀ hd₀ hγ ν] with η hfin
  by_cases hη : η ∈ ancestralEvent 1
  · obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp
      (by rw [← ancestralResistantCount_apply]; exact mem_ancestralEvent_iff.mp hη)
    have hmem : η ∈ {η' | (sensBranchSet η').Finite ∧ (ancestralResistantSet η').Nonempty} :=
      ⟨hfin, ⟨u₀, by simp [hu₀]⟩⟩
    have hunif : uniformOn (ancestralResistantSet η) = Measure.dirac u₀ := by
      classical
      rw [hu₀]; ext s hs; rw [uniformOn_singleton, Measure.dirac_apply' _ hs, Set.indicator_apply]
      simp
    have hind_u : (fun u : List ℕ ↦ (ancestralEvent 1 ×ˢ univ).indicator
        (fun p ↦ f p.2 (ancestralTime p)) (η, u)) = fun u ↦ f u (sensBirthTime η u) := by
      ext u; simp [hη, ancestralTime_apply]
    rw [Set.indicator_of_mem hη]; simp_rw [hind_u, ancestralCellKernel_apply,
      Set.indicator_of_mem hmem, Set.indicator_of_notMem (notMem_compl_iff.mpr hmem),
      add_zero, hunif, lintegral_dirac]
    rw [finsum_eq_single _ u₀ (fun u hu ↦ Set.indicator_of_notMem (by simp [hu₀, hu]) _),
      Set.indicator_of_mem (by simp [hu₀])]
  · simp [hη]

/-- `tsum` variant of `setLIntegral_ancestralResistant_single`. -/
theorem setLIntegral_ancestralResistant_single_tsum {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {f : List ℕ → ℝ → ℝ≥0∞} (hf : ∀ u, Measurable (f u)) :
    (∫⁻ η in ancestralEvent 1,
        ∑' u : List ℕ, (ancestralResistantSet η).indicator (fun u ↦ f u (sensBirthTime η u)) u
        ∂sensTreeMeasure b₀ d₀ γ_N ν) =
      ∫⁻ p in {p | p.1 ∈ ancestralEvent 1}, f p.2 (ancestralTime p)
        ∂sensAncestralCellMeasure b₀ d₀ γ_N ν := by
  rw [← setLIntegral_ancestralResistant_single hb₀ hd₀ hγ ν hf]
  refine setLIntegral_congr_fun_ae (measurableSet_ancestralEvent 1) ?_
  filter_upwards with η hη
  obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp
    (by rw [← ancestralResistantCount_apply]; exact mem_ancestralEvent_iff.mp hη)
  rw [tsum_eq_single u₀ (fun u hu ↦ Set.indicator_of_notMem (by simp [hu₀, hu]) _),
    finsum_eq_single _ u₀ (fun u hu ↦ Set.indicator_of_notMem (by simp [hu₀, hu]) _)]

/-! ### 4. Lemma 3.2 and multi-ancestral depth sum -/

/-- Lemma 3.2(i) (`\label{lem:probaanc}`, Eq. (10), `main.tex:242-246`):
`ℙ(A_1^N) = ((1 - x_N) / (x_N (1 - γ_N))) γ_N`. -/
theorem sensTreeMeasure_real_ancestralEvent_one {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent 1) =
      (1 - genParam b₀ d₀ γ_N) / (genParam b₀ d₀ γ_N * (1 - γ_N)) * γ_N := by
  rw [sensTreeMeasure_real_ancestralEvent_eq hb₀ hd₀ hγ ν le_rfl,
    markedBinaryGWMeasure_real_markedLeafCount_eq_one_and_nil_eq_two
      (divProb_mem_Ioo hb₀ hd₀ hγ) (leafMarkProb_mem_Icc hb₀ hd₀ hγ),
    leafMarkProb_mul_one_sub_divProb_Ico hb₀ hd₀ hγ, markedGenParam_def, ← genParam_apply]
  have hx0 : genParam b₀ d₀ γ_N ≠ 0 := by
    rcases eq_or_lt_of_le hγ.1 with rfl | hγ0
    · have hsq : 1 - 4 * ((1 - 0) * b₀ / (b₀ + d₀)) * (1 - (1 - 0) * b₀ / (b₀ + d₀)) *
          (1 - (b₀ + d₀) * 0 / (d₀ + b₀ * 0)) = ((d₀ - b₀) / (b₀ + d₀)) ^ 2 := by
        field_simp [(by linarith : b₀ + d₀ ≠ 0)]; ring
      rw [genParam_apply, divProb_apply, leafMarkProb_apply, hsq,
        Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hd₀.le) (by linarith))]
      exact ((div_pos (lambda0_pos hd₀) (delta0_pos hb₀ hd₀)).trans_eq
        (by simp [lambda0_apply, delta0_apply])).ne'
    · exact (genParam_bounds hb₀ hd₀ ⟨hγ0, hγ.2⟩).1.ne'
  field_simp [hx0, sub_ne_zero.mpr hγ.2.ne']

/-- Lemma 3.2(i) asymptotic (`\label{eq:1anc}`, `main.tex:244`):
`ℙ(A_1^N) = (2 b₀ / λ₀) γ_N + o(γ_N)`. -/
theorem sensTreeMeasure_real_ancestralEvent_one_isLittleO {b₀ d₀ γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (fun N : ℕ ↦ (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent 1) -
        (2 * b₀ / lambda0 b₀ d₀) * gammaSeq γ α N) =o[atTop] gammaSeq γ α := by
  refine (singleAncestralFactor_sub_isLittleO hb₀ hd₀ hα hγ).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN
  rw [sensTreeMeasure_real_ancestralEvent_one hb₀ hd₀ ⟨hN.1.le, hN.2⟩ ν]

private lemma ae_nil_mem_zero_two_markedBinaryGWMeasure {p β : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᵐ ωm ∂markedBinaryGWMeasure p β, ωm.1 [] = 0 ∨ ωm.1 [] = 2 := by
  have hm : Measurable fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 [] :=
    (measurable_pi_apply []).comp measurable_fst
  rw [ae_iff, show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ¬ (ωm.1 [] = 0 ∨ ωm.1 [] = 2)} =
      (fun ωm ↦ ωm.1 []) ⁻¹' ({0, 2}ᶜ : Set ℕ) by ext; simp [not_or],
    ← Measure.map_apply hm (.compl (by measurability)),
    markedBinaryGWMeasure_map_nil hp, binaryOffspringMeasure_apply]; simp

private lemma ae_markedLeafCount_lt_two_of_nil_ne_two {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᵐ ωm ∂markedBinaryGWMeasure p β, 2 ≤ markedLeafCount ωm → ωm.1 [] = 2 := by
  filter_upwards [ae_nil_mem_zero_two_markedBinaryGWMeasure (β := β) hp] with ωm hω _
  refine hω.resolve_left fun h0 ↦ ?_
  have hset : markedLeafSet ωm ⊆ ({[]} : Set (List ℕ)) := by
    rw [markedLeafSet_of_nil_eq_zero h0]; split_ifs <;> simp
  have : markedLeafCount ωm ≤ 1 :=
    markedLeafCount_apply _ ▸ (Set.ncard_le_ncard hset (finite_singleton [])).trans (by simp)
  omega

/-- Lemma 3.2(ii) exact identity (`\label{lem:probaanc}`, `main.tex:426-431`):
`∑_{k ≥ 2} k ℙ(A_k^N) = (γ_N / (1 - γ_N)) (1 / (1 - 2 p_N) - 1 / x_N)`. -/
theorem tsum_two_le_mul_sensTreeMeasure_real_ancestralEvent {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (∑' k : ℕ, if 2 ≤ k then
        (k : ℝ) * (sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent k) else 0) =
      (γ_N / (1 - γ_N)) * (1 / (1 - 2 * divProb b₀ d₀ γ_N) - 1 / genParam b₀ d₀ γ_N) := by
  let p_N := divProb b₀ d₀ γ_N; let β_N := leafMarkProb b₀ d₀ γ_N
  have hpN := divProb_mem_Ioo hb₀ hd₀ hγ; have hβN := leafMarkProb_mem_Icc hb₀ hd₀ hγ
  have hterm (k : ℕ) : (if 2 ≤ k then
      (k : ℝ) * (sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent k) else 0) =
      (1 / (1 - γ_N)) * if 2 ≤ k then
        (k : ℝ) * (markedBinaryGWMeasure p_N β_N).real {ωm | markedLeafCount ωm = k} else 0 := by
    split_ifs with hk
    · have hae : ({ωm : (List ℕ → ℕ) × (List ℕ → Bool) | markedLeafCount ωm = k ∧
          ωm.1 [] = 2} : Set _) =ᵐ[markedBinaryGWMeasure p_N β_N]
          {ωm | markedLeafCount ωm = k} := by
        filter_upwards [ae_markedLeafCount_lt_two_of_nil_ne_two (β := β_N) hpN] with ωm hω
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω (h ▸ hk)⟩⟩
      rw [sensTreeMeasure_real_ancestralEvent_eq hb₀ hd₀ hγ ν (by omega), measureReal_congr hae]
      ring
    · simp
  rw [tsum_congr hterm, tsum_mul_left,
    tsum_two_le_mul_markedLeafCount_markedBinaryGWMeasure hpN hβN, ← mul_assoc,
    mul_comm (1 / (1 - γ_N)), mul_assoc, leafMarkProb_mul_one_sub_divProb_Ico hb₀ hd₀ hγ,
    markedGenParam_def, ← genParam_apply]; ring

/-- Lemma 3.2(ii) asymptotic (`\label{eq:k2anc}`, `main.tex:251`):
`∑_{k ≥ 2} k ℙ(A_k^N) = (2 b₀ δ₀² / λ₀³) γ_N² + o(γ_N²)`. -/
theorem tsum_two_le_mul_sensTreeMeasure_real_ancestralEvent_isLittleO {b₀ d₀ γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    (fun N : ℕ ↦ (∑' k : ℕ, if 2 ≤ k then (k : ℝ) *
        (sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν).real (ancestralEvent k) else 0) -
        (2 * b₀ * delta0 b₀ d₀ ^ 2 / lambda0 b₀ d₀ ^ 3) * gammaSeq γ α N ^ 2) =o[atTop]
      fun N ↦ gammaSeq γ α N ^ 2 := by
  refine (multiAncestralFactor_sub_isLittleO hb₀ hd₀ hα hγ).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN
  rw [tsum_two_le_mul_sensTreeMeasure_real_ancestralEvent hb₀ hd₀ ⟨hN.1.le, hN.2⟩ ν]

private lemma integrable_and_integral_transfer_sensTreeMeasure {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {f : SensTreeConfig → ℝ} {g : (List ℕ → ℕ) × (List ℕ → Bool) → ℝ}
    (hf_meas : Measurable f) (hf_zero : ∀ η, (η []).2.1 = false → f η = 0)
    (hfg : ∀ η a, (sensBranchSet η).Finite → (η []).2.1 = true → f η = g (cellToMarkedTree η a))
    (hg_int : Integrable g (markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N))) :
    Integrable f (sensTreeMeasure b₀ d₀ γ_N ν) ∧
      ∫ η, f η ∂sensTreeMeasure b₀ d₀ γ_N ν =
        (1 / (1 - γ_N)) * ∫ ωm in {ωm | ωm.1 [] = 2}, g ωm
          ∂markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N) := by
  let S := sensTreeMeasure b₀ d₀ γ_N ν; let A := auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)
  let M := markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N)
  let E : Set SensTreeConfig := {η | (η []).2.1 = true}
  have hS_E := sensTreeMeasure_root_divides_ne_zero (γ_N := γ_N) hb₀ hd₀ ν
  have hM_E₂ := gwTree_root_two_ne_zero hb₀ hd₀ hγ
  have := cond_isProbabilityMeasure hS_E; have := cond_isProbabilityMeasure hM_E₂
  have hmp : MeasurePreserving (fun p : SensTreeConfig × (List ℕ → Bool) ↦
      cellToMarkedTree p.1 p.2) ((S[|E]).prod A) (M[|{ωm | ωm.1 [] = 2}]) :=
    ⟨measurable_cellToMarkedTree,
      sensTreeMeasure_cond_divides_map_cellToMarkedTree hb₀ hd₀ hγ.1 hγ.2 ν⟩
  have hg_cond := (integrable_cond_iff hM_E₂ (measure_ne_top _ _)).mpr hg_int.integrableOn
  have hae_fin : ∀ᵐ η ∂(S[|E]), (sensBranchSet η).Finite ∧ η ∈ E := by
    rw [ae_iff, ProbabilityTheory.cond_apply measurableSet_rootDiv]
    exact mul_eq_zero.mpr (Or.inr (measure_mono_null (t := {η | ¬ (sensBranchSet η).Finite})
      (fun η ⟨h1, h2⟩ hfin ↦ h2 ⟨hfin, h1⟩) (ae_iff.mp (ae_finite_sensBranchSet hb₀ hd₀ hγ ν))))
  let mp_fst : MeasurePreserving Prod.fst ((S[|E]).prod A) (S[|E]) :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hae_prod : (fun p : SensTreeConfig × (List ℕ → Bool) ↦ f p.1) =ᵐ[(S[|E]).prod A]
      fun p ↦ g (cellToMarkedTree p.1 p.2) := by
    filter_upwards [mp_fst.quasiMeasurePreserving.ae hae_fin] with ⟨η, a⟩ h; exact hfg η a h.1 h.2
  have hf_cond : Integrable f (S[|E]) := (mp_fst.integrable_comp hf_meas.aestronglyMeasurable).mp
    (((hmp.integrable_comp hg_cond.aestronglyMeasurable).mpr hg_cond).congr hae_prod.symm)
  have hf_int : Integrable f S := integrableOn_univ.mp (by
    rw [← Set.union_compl_self E]
    exact integrableOn_union.mpr ⟨(integrable_cond_iff hS_E (measure_ne_top _ _)).mp hf_cond,
      integrableOn_zero.congr_fun (fun η hη ↦ (hf_zero η (Bool.eq_false_iff.mpr hη)).symm)
        measurableSet_rootDiv.compl⟩)
  have hc : ∫ η in Eᶜ, f η ∂S = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ hf_zero η (Bool.eq_false_iff.mpr hη)
  refine ⟨hf_int, ?_⟩
  rw [← integral_add_compl measurableSet_rootDiv hf_int, hc, add_zero,
    show ∫ η in E, f η ∂S = S.real E * ∫ η, f η ∂(S[|E]) by
      rw [ProbabilityTheory.cond, integral_smul_measure, Measure.real, ENNReal.toReal_inv,
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀
          (ENNReal.toReal_ne_zero.mpr ⟨hS_E, measure_ne_top _ _⟩), one_mul],
    ← mp_integral_comp mp_fst hf_cond, integral_congr_ae hae_prod,
    mp_integral_comp hmp hg_cond, ProbabilityTheory.cond, integral_smul_measure, Measure.real,
    ENNReal.toReal_inv, smul_eq_mul, ← Measure.real, Measure.real,
    sensTreeMeasure_root_divides hb₀ hd₀ ν,
    ENNReal.toReal_ofReal (div_nonneg hb₀.le (by linarith)), ← Measure.real,
    gwTree_real_root_two hb₀ hd₀ hγ, ← mul_assoc, ← div_eq_mul_inv, rootDiv_div_divProb hb₀ hd₀ hγ]

/-- Integrability of `ancestralDepthSum` under `sensTreeMeasure b₀ d₀ γ_N ν`. -/
theorem integrable_ancestralDepthSum {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Integrable (fun η ↦ (ancestralDepthSum η : ℝ)) (sensTreeMeasure b₀ d₀ γ_N ν) :=
  (integrable_and_integral_transfer_sensTreeMeasure hb₀ hd₀ hγ ν
    (show Measurable fun η ↦ (ancestralDepthSum η : ℝ) from
      (measurable_of_countable _).comp measurable_ancestralDepthSum)
    (fun η h ↦ by have hem := ancestralResistantSet_eq_empty_of_root_false h; simp [
      ancestralDepthSum_of_finite (hem ▸ finite_empty), hem])
    (fun η a hfin _ ↦ by rw [markedLeafDepthSum_cellToMarkedTree hfin a])
    (integrable_markedLeafDepthSum_markedBinaryGWMeasure _
      ⟨(divProb_mem_Ioo hb₀ hd₀ hγ).1.le, (divProb_mem_Ioo hb₀ hd₀ hγ).2⟩)).1

/-- Multi-ancestral depth sum identity (`2 ≤ ancestralResistantCount`) under `sensTreeMeasure`:
`∫_{K ≥ 2} ancestralDepthSum dℙ =`
`(γ_N / (1 - γ_N)) * (2 p_N / (1 - 2 p_N)² - (1 - x_N) / x_N²)`. -/
theorem setIntegral_ancestralDepthSum_two_le {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∫ η in {η | 2 ≤ ancestralResistantCount η}, (ancestralDepthSum η : ℝ)
        ∂sensTreeMeasure b₀ d₀ γ_N ν =
      (γ_N / (1 - γ_N)) *
        (2 * divProb b₀ d₀ γ_N / (1 - 2 * divProb b₀ d₀ γ_N) ^ 2 -
          (1 - genParam b₀ d₀ γ_N) / genParam b₀ d₀ γ_N ^ 2) := by
  let M := markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N)
  have hpN := divProb_mem_Ioo hb₀ hd₀ hγ; have hβN := leafMarkProb_mem_Icc hb₀ hd₀ hγ
  let S2 : Set SensTreeConfig := {η | 2 ≤ ancestralResistantCount η}
  let G2 : Set ((List ℕ → ℕ) × (List ℕ → Bool)) := {ωm | 2 ≤ markedLeafCount ωm}
  have hm2 : MeasurableSet S2 := measurable_ancestralResistantCount measurableSet_Ici
  have hm2_gw : MeasurableSet G2 := measurable_markedLeafCount measurableSet_Ici
  have htrans := (integrable_and_integral_transfer_sensTreeMeasure hb₀ hd₀ hγ ν
    ((show Measurable fun η ↦ (ancestralDepthSum η : ℝ) from
      (measurable_of_countable _).comp measurable_ancestralDepthSum).indicator hm2)
    (fun η h ↦ Set.indicator_of_notMem (by
      simp [S2, ancestralResistantCount_apply, ancestralResistantSet_eq_empty_of_root_false h]) _)
    (fun η a hfin _ ↦ by
      simp only [S2, G2, Set.indicator_apply, mem_ofPred_eq, markedLeafCount_cellToMarkedTree]
      split_ifs
      · exact congrArg Nat.cast (markedLeafDepthSum_cellToMarkedTree hfin a).symm
      · rfl)
    ((integrable_markedLeafDepthSum_markedBinaryGWMeasure _
      ⟨hpN.1.le, hpN.2⟩).indicator hm2_gw)).2
  have hae_M : ({ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 2}.indicator
      (G2.indicator fun ωm ↦ (markedLeafDepthSum ωm : ℝ))) =ᵐ[M]
      G2.indicator fun ωm ↦ (markedLeafDepthSum ωm : ℝ) := by
    filter_upwards [ae_markedLeafCount_lt_two_of_nil_ne_two (β := leafMarkProb b₀ d₀ γ_N) hpN]
      with ωm hω; by_cases h2 : 2 ≤ markedLeafCount ωm <;> [simp [G2, h2, hω h2]; simp [G2, h2]]
  rw [← integral_indicator hm2, htrans, ← integral_indicator (measurableSet_gwRoot 2),
    integral_congr_ae hae_M, integral_indicator hm2_gw,
    setIntegral_markedLeafDepthSum_two_le_markedLeafCount hpN hβN, ← mul_assoc,
    mul_comm (1 / (1 - γ_N)), mul_assoc, leafMarkProb_mul_one_sub_divProb_Ico hb₀ hd₀ hγ,
    markedGenParam_def, ← genParam_apply]; ring

/-! ### 5. Appendix Lemmas A.1 and A.2 -/

private lemma transfer_ancestralResistantCount {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Integrable (fun η ↦ (ancestralResistantCount η : ℝ)) (sensTreeMeasure b₀ d₀ γ_N ν) ∧
      ∫ η, (ancestralResistantCount η : ℝ) ∂sensTreeMeasure b₀ d₀ γ_N ν =
        (1 / (1 - γ_N)) * ∫ ωm in {ωm | ωm.1 [] = 2}, (markedLeafCount ωm : ℝ)
          ∂markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N) :=
  integrable_and_integral_transfer_sensTreeMeasure hb₀ hd₀ hγ ν
    (show Measurable fun η ↦ (ancestralResistantCount η : ℝ) from
      (measurable_of_countable _).comp measurable_ancestralResistantCount)
    (fun η h ↦ by
      simp [ancestralResistantCount_apply, ancestralResistantSet_eq_empty_of_root_false h])
    (fun η a _ _ ↦ by rw [markedLeafCount_cellToMarkedTree])
    (integrable_markedLeafCount_markedBinaryGWMeasure _
      ⟨(divProb_mem_Ioo hb₀ hd₀ hγ).1.le, (divProb_mem_Ioo hb₀ hd₀ hγ).2⟩)

/-- Integrability of `ancestralResistantCount` under `sensTreeMeasure b₀ d₀ γ_N ν`. -/
theorem integrable_ancestralResistantCount {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Integrable (fun η ↦ (ancestralResistantCount η : ℝ)) (sensTreeMeasure b₀ d₀ γ_N ν) :=
  (transfer_ancestralResistantCount hb₀ hd₀ hγ ν).1

private lemma setIntegral_markedLeafCount_nil_eq_zero {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∫ ωm in {ωm | ωm.1 [] = 0}, (markedLeafCount ωm : ℝ) ∂markedBinaryGWMeasure p β =
      β * (1 - p) := by
  have := isProb_binaryOffspring hp
  have hae : ∀ᵐ ωm ∂markedBinaryGWMeasure p β,
      ωm ∈ {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 0} →
      (markedLeafCount ωm : ℝ) = {ωm | ωm.2 [] = true}.indicator (fun _ ↦ (1 : ℝ)) ωm :=
    .of_forall fun ωm h0 ↦ by
      rw [markedLeafCount_apply, markedLeafSet_of_nil_eq_zero h0]
      by_cases hm : ωm.2 [] = true <;> simp [hm]
  have h1 : (gwTreeMeasure (binaryOffspringMeasure (1 - p) 0 p)).real {ω | ω [] = 0} = 1 - p := by
    rw [Measure.real, show {ω : List ℕ → ℕ | ω [] = 0} = (fun ω ↦ ω []) ⁻¹' {0} from rfl,
      ← Measure.map_apply (measurable_pi_apply []) (.singleton 0), gwTreeMeasure_map_eval,
      binaryOffspringMeasure_apply]; simp [ENNReal.toReal_ofReal (by linarith [hp.2] : 0 ≤ 1 - p)]
  have h2 : (Measure.infinitePi fun _ : List ℕ ↦
      bernoulliMeasure true false ⟨β, hβ⟩).real {m | m [] = true} = β := by
    rw [Measure.real, show {m : List ℕ → Bool | m [] = true} = (fun m ↦ m []) ⁻¹' {true} from rfl,
      ← Measure.map_apply (measurable_pi_apply []) (.singleton true),
      Measure.infinitePi_map_eval _ [],
      bernoulliMeasure_apply_of_mem_of_notMem _ (.singleton true) rfl (by decide)]
    simp [ENNReal.coe_toReal]
  have hm_true : MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.2 [] = true} :=
    ((measurable_pi_apply [] : Measurable fun m : List ℕ → Bool ↦ m []).comp measurable_snd)
      (.singleton true)
  rw [setIntegral_congr_ae (measurableSet_gwRoot 0) hae, setIntegral_indicator hm_true,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 0} ∩ {ωm | ωm.2 [] = true} =
        {ω : List ℕ → ℕ | ω [] = 0} ×ˢ {m : List ℕ → Bool | m [] = true} by ext ⟨_, _⟩; simp,
    markedBinaryGWMeasure_of_mem_Icc ⟨hp.1.le, by linarith [hp.2]⟩ hβ, Measure.prod_prod,
    ENNReal.toReal_mul, ← Measure.real, ← Measure.real, h1, h2, mul_comm]

/-- Single-founder expected ancestral resistant cell count:
`𝔼[N_R^{(1)}] = 2 b₀ γ_N / (λ₀ + 2 γ_N b₀)`. -/
theorem integral_ancestralResistantCount {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∫ η, (ancestralResistantCount η : ℝ) ∂sensTreeMeasure b₀ d₀ γ_N ν =
      2 * b₀ * γ_N / (lambda0 b₀ d₀ + 2 * γ_N * b₀) := by
  let p_N := divProb b₀ d₀ γ_N; let β_N := leafMarkProb b₀ d₀ γ_N
  let M := markedBinaryGWMeasure p_N β_N
  have hpN := divProb_mem_Ioo hb₀ hd₀ hγ; have hβN := leafMarkProb_mem_Icc hb₀ hd₀ hγ
  have hint_M := integrable_markedLeafCount_markedBinaryGWMeasure β_N ⟨hpN.1.le, hpN.2⟩
  have hunion : ∫ ωm in {ωm | ωm.1 [] = 0}, (markedLeafCount ωm : ℝ) ∂M +
      ∫ ωm in {ωm | ωm.1 [] = 2}, (markedLeafCount ωm : ℝ) ∂M =
      ∫ ωm, (markedLeafCount ωm : ℝ) ∂M := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun ωm h0 h2 ↦ by
        simp only [mem_ofPred_eq] at h0 h2; omega) (measurableSet_gwRoot 2)
      hint_M.integrableOn hint_M.integrableOn]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_nil_mem_zero_two_markedBinaryGWMeasure (β := β_N) hpN] with ωm hω hnot
    exact absurd hω (by simpa [mem_compl_iff, mem_union, mem_ofPred_eq] using hnot)
  rw [setIntegral_markedLeafCount_nil_eq_zero hpN hβN,
    integral_markedLeafCount_markedBinaryGWMeasure ⟨hpN.1.le, hpN.2⟩ hβN] at hunion
  have htwo : ∫ ωm in {ωm | ωm.1 [] = 2}, (markedLeafCount ωm : ℝ) ∂M =
      β_N * (1 - p_N) / (1 - 2 * p_N) - β_N * (1 - p_N) := by linarith
  have hlam : lambda0 b₀ d₀ + 2 * γ_N * b₀ ≠ 0 := by have := lambda0_pos hd₀; nlinarith [hγ.1]
  have hden' : lambda0 b₀ d₀ + γ_N * 2 * b₀ ≠ 0 := by
    rw [lambda0_apply]; nlinarith [hd₀, hγ.1, hb₀]
  rw [(transfer_ancestralResistantCount hb₀ hd₀ hγ ν).2, htwo, mul_sub,
    show 1 / (1 - γ_N) * (β_N * (1 - p_N) / (1 - 2 * p_N)) =
      (1 / (1 - γ_N) * (β_N * (1 - p_N))) / (1 - 2 * p_N) by ring,
    show 1 / (1 - γ_N) * (β_N * (1 - p_N)) = γ_N / (1 - γ_N) by
      rw [leafMarkProb_mul_one_sub_divProb_Ico hb₀ hd₀ hγ]; ring,
    show p_N = divProb b₀ d₀ γ_N from rfl, one_sub_two_mul_divProb hb₀ hd₀, delta0_apply]
  field_simp [sub_ne_zero.mpr hγ.2.ne', (by linarith : b₀ + d₀ ≠ 0), hlam, hden',
    (by linarith [hpN.2] : 1 - 2 * divProb b₀ d₀ γ_N ≠ 0)]
  rw [lambda0_apply]; ring

private lemma measurePreserving_eval_fst (b₀ d₀ b₁ d₁ γ_N : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (N : ℕ) (j : Fin N) :
    MeasurePreserving (fun ωs : Fin N → RescueConfig ↦ (ωs j).1)
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) (sensTreeMeasure b₀ d₀ γ_N ν) :=
  (⟨measurable_fst, by rw [rescueCellMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]⟩ :
      MeasurePreserving (Prod.fst : RescueConfig → SensTreeConfig)
        (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) (sensTreeMeasure b₀ d₀ γ_N ν)).comp
    (by rw [rescuePopMeasure_def]; exact measurePreserving_eval _ j)

private lemma integrable_pop_term {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] (N : ℕ)
    (j : Fin N) :
    Integrable (fun ωs : Fin N → RescueConfig ↦ (ancestralResistantCount (ωs j).1 : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) := by
  let h := integrable_ancestralResistantCount hb₀ hd₀ hγ ν
  exact ((measurePreserving_eval_fst b₀ d₀ b₁ d₁ γ_N ν N j).integrable_comp
    h.aestronglyMeasurable).mpr h

private lemma popAncestralResistantCount_cast_eq (N : ℕ) :
    (fun ωs : Fin N → RescueConfig ↦ (popAncestralResistantCount ωs : ℝ)) =
      fun ωs ↦ ∑ j : Fin N, (ancestralResistantCount (ωs j).1 : ℝ) := by
  ext ωs; simp [popAncestralResistantCount_apply]

/-- Integrability of `popAncestralResistantCount` under `rescuePopMeasure`. -/
theorem integrable_popAncestralResistantCount {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] (N : ℕ) :
    Integrable (fun ωs : Fin N → RescueConfig ↦ (popAncestralResistantCount ωs : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) := by
  rw [popAncestralResistantCount_cast_eq]
  exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_pop_term hb₀ hd₀ b₁ d₁ hγ ν N j

/-- Appendix Lemma A.1 exact identity (`\label{lem:nbrresistant}`, `main.tex:965-966`):
`𝔼[N_R^N] = (2 b₀ γ_N / (λ₀ + 2 γ_N b₀)) N`. -/
theorem integral_popAncestralResistantCount {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] (N : ℕ) :
    ∫ ωs : Fin N → RescueConfig, (popAncestralResistantCount ωs : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N =
      2 * b₀ * γ_N / (lambda0 b₀ d₀ + 2 * γ_N * b₀) * (N : ℝ) := by
  rw [popAncestralResistantCount_cast_eq,
    integral_finsetSum Finset.univ fun j _ ↦ integrable_pop_term hb₀ hd₀ b₁ d₁ hγ ν N j,
    Finset.sum_congr rfl fun j _ ↦ mp_integral_comp
      (measurePreserving_eval_fst b₀ d₀ b₁ d₁ γ_N ν N j)
      (integrable_ancestralResistantCount hb₀ hd₀ hγ ν),
    integral_ancestralResistantCount hb₀ hd₀ hγ ν, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_comm (N : ℝ)]

/-- Appendix Lemma A.1 asymptotic (`\label{eq:equivnbrmut}`, `main.tex:966`):
`𝔼[N_R^N] ~_{N → ∞} (2 b₀ γ / λ₀) N^{1 - α}`. -/
theorem isEquivalent_integral_popAncestralResistantCount {b₀ d₀ γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (b₁ d₁ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig, (popAncestralResistantCount ωs : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ (2 * b₀ * γ / lambda0 b₀ d₀) * (N : ℝ) ^ (1 - α) := by
  have hlam : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hden : Tendsto (fun N : ℕ ↦ lambda0 b₀ d₀ + 2 * gammaSeq γ α N * b₀) atTop
      (nhds (lambda0 b₀ d₀)) := by
    simpa [mul_zero, zero_mul, add_zero] using
      tendsto_const_nhds.add (((tendsto_gammaSeq_zero γ hα).const_mul 2).mul_const b₀)
  refine Asymptotics.isEquivalent_of_tendsto_one
    ((by simpa only [Pi.div_def, div_self hlam.ne'] using
      (tendsto_const_nhds (x := lambda0 b₀ d₀)).div hden hlam.ne' :
      Tendsto (fun N : ℕ ↦ lambda0 b₀ d₀ / (lambda0 b₀ d₀ + 2 * gammaSeq γ α N * b₀))
        atTop (nhds 1)).congr' ?_)
  filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hden1 : lambda0 b₀ d₀ + 2 * (γ / (N : ℝ) ^ α) * b₀ ≠ 0 := by
    nlinarith [hlam, div_nonneg hγ.le (Real.rpow_nonneg hNpos.le α)]
  rw [Pi.div_apply, integral_popAncestralResistantCount hb₀ hd₀ b₁ d₁ ⟨hN.1.le, hN.2⟩ ν N,
    gammaSeq_apply, Real.rpow_sub hNpos, Real.rpow_one]
  field_simp [hlam.ne', hden1, hNpos.ne', (Real.rpow_pos_of_pos hNpos α).ne', hγ.ne']

/-- Appendix Lemma A.2 exact identity (`\label{lemS1}`, `main.tex:982-985`):
`𝔼[S_i^N(t) | Z^N(0) = (0, 1)] = ω e^{λ₁ t} sfsPartialIntegral b₁ d₁ i (e^{λ₁ t})`. -/
theorem integral_singleResistantSFS {b₁ d₁ ω : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {t : ℝ} (ht : 0 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    ∫ ω_tree, (ctNeutralSFS ω_tree i t : ℝ) ∂ctBinaryTreeMeasure b₁ d₁ ν =
      ω * Real.exp (lambda1 b₁ d₁ * t) *
        sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * t)) := by
  rw [integral_ctNeutralSFS hd₁ hb₁ ν hν_int hν_mean ht hi, lambda1_apply,
    sfsPartialIntegral_apply]

/-- Appendix Lemma A.2 asymptotic (`\label{Gunnarsson}`, `main.tex:986-990`):
`𝔼[S_i^N(t log N) | Z^N(0) = (0, 1)] ~_{N → ∞} ω N^{λ₁ t} sfsShapeIntegral b₁ d₁ i`. -/
theorem isEquivalent_integral_singleResistantSFS {b₁ d₁ ω : ℝ} (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : 1 ≤ i) :
    (fun N : ℕ ↦ ∫ ω_tree, (ctNeutralSFS ω_tree i (timeScale t N) : ℝ)
        ∂ctBinaryTreeMeasure b₁ d₁ ν) ~[atTop]
      fun N : ℕ ↦ ω * (N : ℝ) ^ (lambda1 b₁ d₁ * t) * sfsShapeIntegral b₁ d₁ i := by
  have hts : Tendsto (timeScale t) atTop atTop := by
    simpa [timeScale_def] using
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ht
  refine ((isEquivalent_integral_ctNeutralSFS hd₁ hb₁ ν hν_int hν_mean hi).comp_tendsto
    hts).trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  dsimp only [Function.comp_def]
  rw [← lambda1_apply, exp_mul_timeScale (lambda1 b₁ d₁) t hN, sfsShapeIntegral_apply]

end Papers.arxiv_2303_04069
