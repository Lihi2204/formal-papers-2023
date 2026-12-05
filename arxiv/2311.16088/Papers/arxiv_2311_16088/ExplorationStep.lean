module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Bas Lodewijks,
   "Long-range first-passage percolation on the torus", arXiv:2311.16088,
   https://arxiv.org/abs/2311.16088. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16088.Exploration

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Long-Range First-Passage Percolation on the Torus: Competing-Exponentials Exploration Steps

This module builds on `Papers.«arxiv-2311.16088».Exploration` to formalize in Lean with
standard Lean axioms the three-way edge-space decomposition and competing-exponentials Markov
property of the continuous-time exploration process from Remco van der Hofstad and Bas
Lodewijks, *Long-range first-passage percolation on the torus*, `arXiv:2311.16088`:

1. **Three-way cut-edge partition and measure preservation**: `edgeInS`, `edgeCross`, `edgeRem`,
   `cutPairOfEdge`, `threeWayEdgeConfigEquiv`, `measurePreserving_threeWayEdgeConfigEquiv`, and
   coordinate-projection identities separating internal, cut, and exterior edges.
2. **Competing-exponentials step law on vertex subsets**: `cutRate`, `subset_edge_partition_split`,
   and joint cumulative distribution factorization `subset_explorationIncrement_joint_cdf`.
3. **Joint i.i.d. unit-rate exponential exploration increments**: `subsetExplorationIncrement`,
   `hasLaw_subsetExplorationIncrement_pi`, `explorationIncrement`, and
   `hasLaw_explorationIncrement_pi`.

## Main declarations

* `Papers.«arxiv-2311.16088».threeWayEdgeConfigEquiv`,
  `Papers.«arxiv-2311.16088».measurePreserving_threeWayEdgeConfigEquiv`
* `Papers.«arxiv-2311.16088».cutRate`,
  `Papers.«arxiv-2311.16088».subsetExplorationIncrement`,
  `Papers.«arxiv-2311.16088».hasLaw_subsetExplorationIncrement_pi`
* `Papers.«arxiv-2311.16088».explorationIncrement`,
  `Papers.«arxiv-2311.16088».hasLaw_explorationIncrement_pi`

## Source correspondence

* Section 2.1 (`sec:birth`, eq. `eq:lambdaj`) and Section 2.2 (`sec-growth-rate-CTBP`):
  competing-exponentials inter-discovery increments `hasLaw_explorationIncrement_pi` and
  subset-restricted counterpart `hasLaw_subsetExplorationIncrement_pi`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2311_16088

namespace Papers.arxiv_2311_16088

/-! ### 1. Three-Way Cut-Edge Partition and Competing Exponentials -/

/-- Predicate stating that both endpoints of the undirected torus edge `e` lie in `S`. -/
def edgeInS {d m : ℕ} (S : Finset (DiscreteTorus d m)) (e : TorusEdge d m) : Prop :=
  ∀ u ∈ e.1, u ∈ S

theorem edgeInS_iff {d m : ℕ} {S : Finset (DiscreteTorus d m)} {e : TorusEdge d m} :
    edgeInS S e ↔ ∀ u ∈ e.1, u ∈ S := by rfl

/-- Decidability of `edgeInS S`. -/
instance instDecidablePredEdgeInS {d m : ℕ} (S : Finset (DiscreteTorus d m)) :
    DecidablePred (edgeInS S) := fun e ↦
  decidable_of_bool
    (e.1.lift ⟨fun u v ↦ decide (u ∈ S ∧ v ∈ S), fun _ _ ↦ by simp [and_comm]⟩) (by
      rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ u v =>
        simp [edgeInS_iff, Sym2.mem_iff, forall_eq_or_imp])

/-- Predicate stating that `e` crosses between `S` and `U \ S`. -/
def edgeCross {d m : ℕ} (S U : Finset (DiscreteTorus d m)) (e : TorusEdge d m) : Prop :=
  ∃ x ∈ S, ∃ y ∈ U \ S, e.1 = s(x, y)

theorem edgeCross_iff {d m : ℕ} {S U : Finset (DiscreteTorus d m)} {e : TorusEdge d m} :
    edgeCross S U e ↔ ∃ x ∈ S, ∃ y ∈ U \ S, e.1 = s(x, y) := by rfl

/-- Decidability of `edgeCross S U`. -/
instance instDecidablePredEdgeCross {d m : ℕ} (S U : Finset (DiscreteTorus d m)) :
    DecidablePred (edgeCross S U) := fun _ ↦ decidable_of_iff _ edgeCross_iff.symm

/-- Predicate for edges neither internal to `S` nor crossing between `S` and `U \ S`. -/
def edgeRem {d m : ℕ} (S U : Finset (DiscreteTorus d m)) (e : TorusEdge d m) : Prop :=
  ¬edgeInS S e ∧ ¬edgeCross S U e

theorem edgeRem_iff {d m : ℕ} {S U : Finset (DiscreteTorus d m)} {e : TorusEdge d m} :
    edgeRem S U e ↔ ¬edgeInS S e ∧ ¬edgeCross S U e := by rfl

/-- Decidability of `edgeRem S U`. -/
instance instDecidablePredEdgeRem {d m : ℕ} (S U : Finset (DiscreteTorus d m)) :
    DecidablePred (edgeRem S U) := fun _ ↦ decidable_of_iff _ edgeRem_iff.symm

private noncomputable def cutEdgeEquiv {d m : ℕ} (S U : Finset (DiscreteTorus d m)) :
    {e : TorusEdge d m // edgeCross S U e} ≃ ↥(S ×ˢ (U \ S)) where
  toFun e := ⟨let x := Classical.choose e.2
    let hx := Classical.choose_spec e.2
    let y := Classical.choose hx.2
    (x, y), Finset.mem_product.mpr ⟨(Classical.choose_spec e.2).1,
      (Classical.choose_spec (Classical.choose_spec e.2).2).1⟩⟩
  invFun p :=
    let hne : p.1.1 ≠ p.1.2 := fun h ↦ by
      have hp := Finset.mem_product.mp p.2
      exact (Finset.mem_sdiff.mp hp.2).2 (h ▸ hp.1)
    ⟨mkTorusEdge hne,
      ⟨p.1.1, (Finset.mem_product.mp p.2).1, p.1.2, (Finset.mem_product.mp p.2).2,
        mkTorusEdge_val hne⟩⟩
  left_inv e := by
    ext1; dsimp only; apply Subtype.ext; rw [mkTorusEdge_val]
    exact (Classical.choose_spec (Classical.choose_spec e.2).2).2.symm
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hp⟩
    have ha := (Finset.mem_product.mp hp).1
    have hb := (Finset.mem_product.mp hp).2
    ext1; dsimp only
    have hne : a ≠ b := fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
    let e₀ : TorusEdge d m := mkTorusEdge hne
    have hcross : edgeCross S U e₀ := ⟨a, ha, b, hb, by dsimp [e₀]; rw [mkTorusEdge_val]⟩
    have hyUS := (Classical.choose_spec (Classical.choose_spec hcross).2).1
    have heq := (Classical.choose_spec (Classical.choose_spec hcross).2).2
    have hs : s(Classical.choose hcross, Classical.choose (Classical.choose_spec hcross).2) =
        s(a, b) := heq.symm.trans (by dsimp [e₀]; rw [mkTorusEdge_val])
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; exact (Finset.mem_sdiff.mp hyUS).2 (h2 ▸ ha)

private lemma edgeInS_disjoint_edgeCross {d m : ℕ} (S U : Finset (DiscreteTorus d m))
    (e : TorusEdge d m) : ¬(edgeInS S e ∧ edgeCross S U e) := by
  rintro ⟨hin, ⟨x, _, y, hyUS, heq⟩⟩
  exact (Finset.mem_sdiff.mp hyUS).2 (hin y (heq ▸ Sym2.mem_mk_right x y))

private noncomputable def threeWayEdgePartitionEquiv {d m : ℕ}
    (S U : Finset (DiscreteTorus d m)) :
    ({e : TorusEdge d m // edgeInS S e} ⊕ ↥(S ×ˢ (U \ S))) ⊕
      {e : TorusEdge d m // edgeRem S U e} ≃ TorusEdge d m where
  toFun
    | Sum.inl (Sum.inl e) => e.1
    | Sum.inl (Sum.inr p) => ((cutEdgeEquiv S U).symm p).1
    | Sum.inr e => e.1
  invFun e :=
    if h1 : edgeInS S e then Sum.inl (Sum.inl ⟨e, h1⟩)
    else if h2 : edgeCross S U e then Sum.inl (Sum.inr (cutEdgeEquiv S U ⟨e, h2⟩))
    else Sum.inr ⟨e, h1, h2⟩
  left_inv
    | Sum.inl (Sum.inl e) => by simp [e.2]
    | Sum.inl (Sum.inr p) => by
      dsimp only
      have h2 := ((cutEdgeEquiv S U).symm p).2
      have h1 : ¬edgeInS S ((cutEdgeEquiv S U).symm p).1 := fun h ↦
        edgeInS_disjoint_edgeCross S U _ ⟨h, h2⟩
      simp [h1, h2]
    | Sum.inr e => by simp [e.2.1, e.2.2]
  right_inv e := by dsimp only; split_ifs <;> simp

/-- Measurable equivalence splitting an edge configuration into `S`-internal, `(S, U \ S)`-cut,
and remaining coordinates. -/
noncomputable def threeWayEdgeConfigEquiv {d m : ℕ}
    (S U : Finset (DiscreteTorus d m)) :
    (TorusEdge d m → ℝ) ≃ᵐ
      (({e : TorusEdge d m // edgeInS S e} → ℝ) × (↥(S ×ˢ (U \ S)) → ℝ)) ×
        ({e : TorusEdge d m // edgeRem S U e} → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : TorusEdge d m ↦ ℝ)
    (threeWayEdgePartitionEquiv S U)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).prodCongr
        (MeasurableEquiv.refl ({e : TorusEdge d m // edgeRem S U e} → ℝ))))

theorem threeWayEdgeConfigEquiv_apply_left_left {d m : ℕ}
    (S U : Finset (DiscreteTorus d m)) (E : TorusEdge d m → ℝ)
    (e : {e : TorusEdge d m // edgeInS S e}) :
    (threeWayEdgeConfigEquiv S U E).1.1 e = E e.1 := by rfl

theorem threeWayEdgeConfigEquiv_apply_right {d m : ℕ}
    (S U : Finset (DiscreteTorus d m)) (E : TorusEdge d m → ℝ)
    (e : {e : TorusEdge d m // edgeRem S U e}) :
    (threeWayEdgeConfigEquiv S U E).2 e = E e.1 := by rfl

/-- Canonical undirected torus edge associated with a cut pair in `S ×ˢ (U \ S)`. -/
noncomputable def cutPairOfEdge {d m : ℕ} (S U : Finset (DiscreteTorus d m))
    (xy : ↥(S ×ˢ (U \ S))) : TorusEdge d m :=
  ((cutEdgeEquiv S U).symm xy).1

theorem threeWayEdgeConfigEquiv_apply_left_right {d m : ℕ}
    (S U : Finset (DiscreteTorus d m)) (E : TorusEdge d m → ℝ)
    (xy : ↥(S ×ˢ (U \ S))) :
    (threeWayEdgeConfigEquiv S U E).1.2 xy = E (cutPairOfEdge S U xy) := by rfl

theorem threeWayEdgeConfigEquiv_symm_nonneg {d m : ℕ}
    (S U : Finset (DiscreteTorus d m))
    {f₁ : {e : TorusEdge d m // edgeInS S e} → ℝ}
    {f₂ : ↥(S ×ˢ (U \ S)) → ℝ}
    {f₃ : {e : TorusEdge d m // edgeRem S U e} → ℝ}
    (hf₁ : ∀ e, 0 ≤ f₁ e) (hf₂ : ∀ xy, 0 ≤ f₂ xy) (hf₃ : ∀ e, 0 ≤ f₃ e) :
    ∀ e : TorusEdge d m, 0 ≤ (threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃) e := fun e ↦ by
  rcases (threeWayEdgePartitionEquiv S U).surjective e with ⟨(e1 | xy) | e3, rfl⟩
  · have h := threeWayEdgeConfigEquiv_apply_left_left S U
      ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) e1
    rw [MeasurableEquiv.apply_symm_apply] at h; exact (hf₁ e1).trans_eq h
  · have h := threeWayEdgeConfigEquiv_apply_left_right S U
      ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) xy
    rw [MeasurableEquiv.apply_symm_apply] at h; exact (hf₂ xy).trans_eq h
  · have h := threeWayEdgeConfigEquiv_apply_right S U
      ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) e3
    rw [MeasurableEquiv.apply_symm_apply] at h; exact (hf₃ e3).trans_eq h

theorem cutPairOfEdge_val {d m : ℕ} (S U : Finset (DiscreteTorus d m))
    (xy : ↥(S ×ˢ (U \ S))) :
    (cutPairOfEdge S U xy).1 = s(xy.1.1, xy.1.2) := by
  change (mkTorusEdge _).1 = s(xy.1.1, xy.1.2)
  rw [mkTorusEdge_val]

theorem edgeWeight_cutPairOfEdge {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) {S U : Finset (DiscreteTorus d m)}
    (xy : ↥(S ×ˢ (U \ S))) :
    pairWeight p α E xy.1.1 xy.1.2 =
      edgeNorm p (cutPairOfEdge S U xy) ^ α * E (cutPairOfEdge S U xy) := by
  have hne : xy.1.1 ≠ xy.1.2 := fun h ↦
    (Finset.mem_sdiff.mp (Finset.mem_product.mp xy.2).2).2 (h ▸ (Finset.mem_product.mp xy.2).1)
  rw [pairWeight_of_ne p α E hne, edgeWeight_def]
  have hsub : mkTorusEdge hne = cutPairOfEdge S U xy :=
    Subtype.ext ((mkTorusEdge_val hne).trans (cutPairOfEdge_val S U xy).symm)
  rw [hsub]

theorem measurePreserving_threeWayEdgeConfigEquiv {d m : ℕ} [NeZero m]
    (S U : Finset (DiscreteTorus d m)) :
    MeasurePreserving (threeWayEdgeConfigEquiv S U) (edgeSpaceMeasure d m)
      (((Measure.pi fun _ : {e : TorusEdge d m // edgeInS S e} ↦ expMeasure 1).prod
          (Measure.pi fun _ : ↥(S ×ˢ (U \ S)) ↦ expMeasure 1)).prod
        (Measure.pi fun _ : {e : TorusEdge d m // edgeRem S U e} ↦ expMeasure 1)) := by
  let μin := Measure.pi fun _ : {e : TorusEdge d m // edgeInS S e} ↦ expMeasure 1
  let μcut := Measure.pi fun _ : ↥(S ×ˢ (U \ S)) ↦ expMeasure 1
  let μrem := Measure.pi fun _ : {e : TorusEdge d m // edgeRem S U e} ↦ expMeasure 1
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : TorusEdge d m ↦ ℝ)
        (threeWayEdgePartitionEquiv S U)).symm
      (edgeSpaceMeasure d m)
      (Measure.pi fun _ : ({e : TorusEdge d m // edgeInS S e} ⊕ ↥(S ×ˢ (U \ S))) ⊕
        {e : TorusEdge d m // edgeRem S U e} ↦ expMeasure 1) := by
    rw [edgeSpaceMeasure_def]
    exact (measurePreserving_piCongrLeft (fun _ ↦ expMeasure 1)
      (threeWayEdgePartitionEquiv S U)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ) :
        (({e : TorusEdge d m // edgeInS S e} ⊕ ↥(S ×ˢ (U \ S))) ⊕
          {e : TorusEdge d m // edgeRem S U e} → ℝ) ≃ᵐ
          (({e : TorusEdge d m // edgeInS S e} ⊕ ↥(S ×ˢ (U \ S)) → ℝ) ×
            ({e : TorusEdge d m // edgeRem S U e} → ℝ)))
      (Measure.pi fun _ ↦ expMeasure 1)
      ((Measure.pi fun _ ↦ expMeasure 1).prod μrem) :=
    measurePreserving_sumPiEquivProdPi _
  have h3 : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).prodCongr
        (MeasurableEquiv.refl ({e : TorusEdge d m // edgeRem S U e} → ℝ)))
      ((Measure.pi fun _ ↦ expMeasure 1).prod μrem)
      ((μin.prod μcut).prod μrem) :=
    (measurePreserving_sumPiEquivProdPi _).prod (MeasurePreserving.id _)
  exact h3.comp (h2.comp h1)

private lemma pi_restrict_cut_map_min_scaled {ι : Type} [Fintype ι] [Nonempty ι]
    {r c : ι → ℝ} (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 ≤ c i) :
    (((Measure.pi fun _ : ι ↦ expMeasure 1).restrict {w | ∀ i, r i * c i < w i}).map
      fun w ↦ (∑ i, r i) * Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i / r i - c i) =
      ENNReal.ofReal (Real.exp (-∑ i, r i * c i)) • expMeasure 1 := by
  have hrc : ∀ i, 0 ≤ r i * c i := fun i ↦ mul_nonneg (hr i).le (hc i)
  have hshift := pi_restrict_Ioi_map_sub_expMeasure hrc
  let φ : (ι → ℝ) → (ι → ℝ) := fun w i ↦ w i - r i * c i
  let ψ : (ι → ℝ) → ℝ := fun u ↦ (∑ i, r i) * Finset.univ.inf' Finset.univ_nonempty fun i ↦
    u i / r i
  have hcomp : (fun w : ι → ℝ ↦
      (∑ i, r i) * Finset.univ.inf' Finset.univ_nonempty fun i ↦ w i / r i - c i) = ψ ∘ φ := by
    ext w; dsimp only [Function.comp_apply, ψ, φ]
    congr 1; refine Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    rw [sub_div, mul_div_cancel_left₀ _ (hr i).ne']
  have hφ_meas : AEMeasurable φ
      ((Measure.pi fun _ : ι ↦ expMeasure 1).restrict {w | ∀ i, r i * c i < w i}) :=
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i).sub measurable_const).aemeasurable
  have hψ_meas : Measurable ψ := by
    refine measurable_const.mul ?_
    classical
    simpa [Finset.inf'_univ_eq_ciInf] using
      Measurable.iInf fun i ↦ (measurable_pi_apply i).div_const (r i)
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hφ_meas, hshift,
    Measure.map_smul]
  · congr 1
    have hlaw_i : ∀ i : ι, HasLaw (fun u : ι → ℝ ↦ u i / r i) (expMeasure (r i))
        (Measure.pi fun _ : ι ↦ expMeasure 1) := fun i ↦ by
      have heval : HasLaw (Function.eval i) (expMeasure 1)
          (Measure.pi fun _ : ι ↦ expMeasure 1) :=
        (measurePreserving_eval (fun _ : ι ↦ expMeasure 1) i).hasLaw
      have hmul : HasLaw ((r i)⁻¹ * ·) (expMeasure (r i)) (expMeasure 1) := by
        have hm := TauCeti.Probability.expMeasure_map_const_mul (r := (1 : ℝ))
          (inv_pos.mpr (hr i))
        rw [one_div, inv_inv] at hm
        exact ⟨(measurable_const_mul (r i)⁻¹).aemeasurable, hm⟩
      have hcomp' := hmul.comp heval
      refine hcomp'.congr (ae_of_all _ fun u ↦ ?_)
      simp [div_eq_mul_inv, mul_comm]
    have hmin_law : HasLaw (fun u : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ u i / r i)
        (expMeasure (∑ i, r i)) (Measure.pi fun _ : ι ↦ expMeasure 1) := by
      classical
      have haux : ∀ (s : Finset ι) (hs : s.Nonempty),
          HasLaw (fun u : ι → ℝ ↦ s.inf' hs fun i ↦ u i / r i)
            (expMeasure (∑ i ∈ s, r i)) (Measure.pi fun _ : ι ↦ expMeasure 1) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => exact False.elim (Finset.not_nonempty_empty hs)
        | cons a s ha ih =>
          by_cases hs_ne : s.Nonempty
          · have hind_pair : IndepFun (fun u : ι → ℝ ↦ u a / r a)
                (fun u : ι → ℝ ↦ s.inf' hs_ne fun i ↦ u i / r i)
                (Measure.pi fun _ : ι ↦ expMeasure 1) := by
              have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
              have hind_eval := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι ↦ expMeasure 1)
                (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)).indepFun_finset {a} s hdisj
                (fun i ↦ measurable_pi_apply i)
              let g₁ : (↥({a} : Finset ι) → ℝ) → ℝ :=
                fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩ / r a
              let g₂ : (↥s → ℝ) → ℝ :=
                fun f ↦ s.attach.inf' (Finset.attach_nonempty_iff.mpr hs_ne) fun i ↦ f i / r i.1
              have hg₁ : Measurable g₁ :=
                (measurable_pi_apply (X := fun _ : ↥({a} : Finset ι) ↦ ℝ)
                  ⟨a, Finset.mem_singleton_self a⟩).div_const (r a)
              have hg₂ : Measurable g₂ := by
                let _ : Nonempty ↥s := hs_ne.to_subtype
                have heq : g₂ = fun f ↦ ⨅ i : ↥s, f i / r i.1 := by
                  ext f; dsimp [g₂]
                  rw [← Finset.inf'_univ_eq_ciInf]
                  exact Finset.inf'_congr (Finset.attach_nonempty_iff.mpr hs_ne)
                    (Finset.univ_eq_attach (s := s)).symm fun _ _ ↦ rfl
                rw [heq]
                exact Measurable.iInf fun i ↦
                  (measurable_pi_apply (X := fun _ : ↥s ↦ ℝ) i).div_const (r i.1)
              have hcomp' := hind_eval.comp hg₁ hg₂
              refine hcomp'.congr (ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
              · rfl
              · dsimp [Function.comp_apply, g₂]
                exact le_antisymm
                  (Finset.le_inf' _ _ fun j hj ↦ Finset.inf'_le
                    (fun i : ↥s ↦ u i.1 / r i.1) (Finset.mem_attach s ⟨j, hj⟩))
                  (Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le (fun i ↦ u i / r i) j.2)
            have hr_s : 0 < ∑ i ∈ s, r i := Finset.sum_pos (fun i _ ↦ hr i) hs_ne
            have hm := TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun (hr a) hr_s
              hind_pair (hlaw_i a) (ih hs_ne)
            rw [Finset.sum_cons]
            refine hm.congr (ae_of_all _ fun u ↦ ?_)
            exact Finset.inf'_cons (b := a) (f := fun i ↦ u i / r i) hs_ne (hb := ha)
          · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs_ne
            subst hs_empty
            simpa using hlaw_i a
      exact haux Finset.univ Finset.univ_nonempty
    have hR_pos : 0 < ∑ i : ι, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
    have hscale : HasLaw (fun x : ℝ ↦ (∑ i, r i) * x) (expMeasure ((∑ i, r i) / (∑ i, r i)))
        (expMeasure (∑ i, r i)) :=
      ⟨(measurable_const_mul _).aemeasurable, TauCeti.Probability.expMeasure_map_const_mul hR_pos⟩
    have hres := hscale.comp hmin_law
    rw [div_self hR_pos.ne'] at hres
    exact hres.map_eq
  · exact hψ_meas.aemeasurable

/-- Cut rate `∑_{x ∈ S} ∑_{y ∈ U \ S} ‖x - y‖_p^{-α}` exiting `S` into `U \ S`. -/
noncomputable def cutRate {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (S U : Finset (DiscreteTorus d m)) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ U \ S, torusNorm p (x - y) ^ (-α)

theorem cutRate_eq_sum_prod {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (S U : Finset (DiscreteTorus d m)) :
    cutRate p α S U = ∑ xy : ↥(S ×ˢ (U \ S)),
      edgeNorm p (cutPairOfEdge S U xy) ^ (-α) := by
  rw [cutRate, ← Finset.sum_product']
  rw [← Finset.sum_attach (S ×ˢ (U \ S)), Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  rw [edgeNorm_def, cutPairOfEdge_val]
  simp only [Sym2.lift_mk]

theorem cutRate_pos {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    {S U : Finset (DiscreteTorus d m)} (hSU : S ⊆ U) {v : DiscreteTorus d m} (hv : v ∈ S)
    (hlt : S.card < U.card) :
    0 < cutRate p α S U := by
  have hUS : (U \ S).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_sdiff_of_subset hSU]; omega)
  obtain ⟨y₀, hy₀⟩ := hUS
  have hxy : v - y₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ (Finset.mem_sdiff.mp hy₀).2 (h ▸ hv)
  refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (torusNorm_nonneg hp _) _) ⟨v, hv, ?_⟩
  exact Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg (torusNorm_nonneg hp _) _)
    ⟨y₀, hy₀, Real.rpow_pos_of_pos (torusNorm_pos_of_ne_zero hp hxy) _⟩

theorem cutRate_univ {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (S : Finset (DiscreteTorus d m)) :
    cutRate p α S Finset.univ = explorationRate p α S := by
  rw [cutRate, explorationRate_def]

theorem cutRate_def {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (S U : Finset (DiscreteTorus d m)) :
    cutRate p α S U = ∑ x ∈ S, ∑ y ∈ U \ S, torusNorm p (x - y) ^ (-α) := by rfl

theorem expMeasure_one_ae_pos_all {ι : Type*} [Fintype ι] :
    ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ expMeasure 1), ∀ i : ι, 0 < x i :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ expMeasure 1) i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)

theorem ae_edgeSpaceMeasure_pos {d m : ℕ} [NeZero m] :
    ∀ᵐ E ∂edgeSpaceMeasure d m, ∀ e : TorusEdge d m, 0 < E e := by
  rw [edgeSpaceMeasure_def]
  exact expMeasure_one_ae_pos_all

theorem ae_injOn_subsetTransmissionTime_edgeSpace {d m : ℕ} [NeZero m] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (α : ℝ) :
    ∀ᵐ E ∂edgeSpaceMeasure d m, ∀ (S : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m),
      v ∈ S → Set.InjOn (subsetTransmissionTime p α E S v) (S : Set (DiscreteTorus d m)) := by
  rw [edgeSpaceMeasure_def]
  exact ae_injective_subsetTransmissionTime hp α ((isIidRateOneExp_iff _ _).mpr
    ⟨ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : TorusEdge d m ↦ expMeasure 1) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id),
      fun e ↦ (measurePreserving_eval (fun _ : TorusEdge d m ↦ expMeasure 1) e).hasLaw⟩)

theorem subset_edge_partition_split {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    {S U : Finset (DiscreteTorus d m)} (hSU : S ⊆ U) {v : DiscreteTorus d m} (hv : v ∈ S) :
    ∀ (f₁ : {e : TorusEdge d m // edgeInS S e} → ℝ)
      (f₂ : ↥(S ×ˢ (U \ S)) → ℝ)
      (f₃ : {e : TorusEdge d m // edgeRem S U e} → ℝ),
      let E := (threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)
      (∀ e : {e : TorusEdge d m // edgeInS S e}, 0 ≤ f₁ e) →
      (∀ xy : ↥(S ×ˢ (U \ S)), 0 ≤ f₂ xy) →
      (∀ e : {e : TorusEdge d m // edgeRem S U e}, 0 ≤ f₃ e) →
      Set.InjOn (subsetTransmissionTime p α E U v) U →
      (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v (S.card - 1)) = S ↔
        ∀ xy : ↥(S ×ˢ (U \ S)),
          let E_S : TorusEdge d m → ℝ := fun e ↦
            if h : edgeInS S e then f₁ ⟨e, h⟩ else 0
          let t_S := S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E_S S v)
          let r := fun xy : ↥(S ×ˢ (U \ S)) ↦ edgeNorm p (cutPairOfEdge S U xy) ^ (-α)
          let c := fun xy : ↥(S ×ˢ (U \ S)) ↦ t_S - subsetTransmissionTime p α E_S S v xy.1.1
          r xy * c xy < f₂ xy) := by
  intro f₁ f₂ f₃ E hf₁ hf₂ hf₃ hinj
  have hE_nn : ∀ e : TorusEdge d m, 0 ≤ E e :=
    threeWayEdgeConfigEquiv_symm_nonneg S U hf₁ hf₂ hf₃
  let E_S : TorusEdge d m → ℝ := fun e ↦ if h : edgeInS S e then f₁ ⟨e, h⟩ else 0
  have hcongr_S : ∀ e : TorusEdge d m, (∀ u ∈ e.1, u ∈ S) → E e = E_S e := fun e he ↦ by
    have h1 : edgeInS S e := he
    have he1 : E e = f₁ ⟨e, h1⟩ := by
      have := threeWayEdgeConfigEquiv_apply_left_left S U E ⟨e, h1⟩
      simpa [E] using this.symm
    rw [he1]
    simp [E_S, h1]
  have hst : ∀ x, subsetTransmissionTime p α E S v x = subsetTransmissionTime p α E_S S v x :=
    fun x ↦ subsetTransmissionTime_congr_edges p α hcongr_S v x
  rw [subsetFppBall_subsetDiscoveryTime_eq_iff hE_nn hSU hv hinj]
  constructor
  · intro h xy
    have hxS : xy.1.1 ∈ S := (Finset.mem_product.mp xy.2).1
    have hyUS : xy.1.2 ∈ U \ S := (Finset.mem_product.mp xy.2).2
    have hlt_xy := h xy.1.1 hxS xy.1.2 hyUS
    have hwt : pairWeight p α E xy.1.1 xy.1.2 =
        edgeNorm p (cutPairOfEdge S U xy) ^ α * f₂ xy := by
      rw [edgeWeight_cutPairOfEdge p α E xy]
      have hf2_eq : E (cutPairOfEdge S U xy) = f₂ xy := by
        have := threeWayEdgeConfigEquiv_apply_left_right S U E xy
        simpa [E, cutPairOfEdge] using this.symm
      rw [hf2_eq]
    have hr_pos : 0 < edgeNorm p (cutPairOfEdge S U xy) ^ (-α) := by
      have hne : xy.1.1 ≠ xy.1.2 := fun heq ↦ (Finset.mem_sdiff.mp hyUS).2 (heq ▸ hxS)
      exact Real.rpow_pos_of_pos (by
        rw [edgeNorm_def, cutPairOfEdge_val]
        simpa [Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)) (-α)
    have hmul : edgeNorm p (cutPairOfEdge S U xy) ^ α *
        edgeNorm p (cutPairOfEdge S U xy) ^ (-α) = 1 := by
      have hn_pos : 0 < edgeNorm p (cutPairOfEdge S U xy) := by
        have hne : xy.1.1 ≠ xy.1.2 := fun heq ↦ (Finset.mem_sdiff.mp hyUS).2 (heq ▸ hxS)
        rw [edgeNorm_def, cutPairOfEdge_val]
        simpa [Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    rw [hwt] at hlt_xy
    have hsup_eq : S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E S v) =
        S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E_S S v) :=
      Finset.sup'_congr ⟨v, hv⟩ rfl fun u _ ↦ hst u
    have hsub_lt : S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E_S S v) -
        subsetTransmissionTime p α E_S S v xy.1.1 <
        edgeNorm p (cutPairOfEdge S U xy) ^ α * f₂ xy := by
      have h1 : subsetTransmissionTime p α E S v xy.1.1 =
          subsetTransmissionTime p α E_S S v xy.1.1 := hst xy.1.1
      linarith
    have h1 := mul_lt_mul_of_pos_left hsub_lt hr_pos
    calc edgeNorm p (cutPairOfEdge S U xy) ^ (-α) *
          (S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E_S S v) -
            subsetTransmissionTime p α E_S S v xy.1.1)
        < edgeNorm p (cutPairOfEdge S U xy) ^ (-α) *
            (edgeNorm p (cutPairOfEdge S U xy) ^ α * f₂ xy) := h1
      _ = (edgeNorm p (cutPairOfEdge S U xy) ^ α *
            edgeNorm p (cutPairOfEdge S U xy) ^ (-α)) * f₂ xy := by ring
      _ = f₂ xy := by rw [hmul, one_mul]
  · intro h x hx y hy
    let xy : ↥(S ×ˢ (U \ S)) := ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
    have hlt_f2 := h xy
    have hwt : pairWeight p α E x y = edgeNorm p (cutPairOfEdge S U xy) ^ α * f₂ xy := by
      rw [edgeWeight_cutPairOfEdge p α E xy]
      have hf2_eq : E (cutPairOfEdge S U xy) = f₂ xy := by
        have := threeWayEdgeConfigEquiv_apply_left_right S U E xy
        simpa [E, cutPairOfEdge] using this.symm
      rw [hf2_eq]
    have hn_pos : 0 < edgeNorm p (cutPairOfEdge S U xy) := by
      have hne : x ≠ y := fun heq ↦ (Finset.mem_sdiff.mp hy).2 (heq ▸ hx)
      rw [edgeNorm_def, cutPairOfEdge_val]
      simpa [Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)
    have hα_pos : 0 < edgeNorm p (cutPairOfEdge S U xy) ^ α := Real.rpow_pos_of_pos hn_pos α
    have hmul : edgeNorm p (cutPairOfEdge S U xy) ^ α *
        edgeNorm p (cutPairOfEdge S U xy) ^ (-α) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have h1 := mul_lt_mul_of_pos_left hlt_f2 hα_pos
    rw [← mul_assoc, hmul, one_mul] at h1
    rw [hwt]
    have hst_x : subsetTransmissionTime p α E S v x = subsetTransmissionTime p α E_S S v x := hst x
    have hsup_eq : S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E S v) =
        S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E_S S v) :=
      Finset.sup'_congr ⟨v, hv⟩ rfl fun u _ ↦ hst u
    have h1' : S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α E_S S v) -
        subsetTransmissionTime p α E_S S v x <
        edgeNorm p (cutPairOfEdge S U xy) ^ α * f₂ xy := h1
    linarith [hst_x, hsup_eq]

theorem measurableSet_subsetFppBall_eq {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (U S : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m) (k : ℕ) :
    MeasurableSet {E : TorusEdge d m → ℝ |
      subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S} := by
  have hset : {E : TorusEdge d m → ℝ |
      subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S} =
      (⋂ u ∈ S, {E | u ∈ U ∧
        subsetTransmissionTime p α E U v u ≤ subsetDiscoveryTime p α E U v k}) ∩
        (⋂ u ∈ U \ S, {E | ¬(u ∈ U ∧
          subsetTransmissionTime p α E U v u ≤ subsetDiscoveryTime p α E U v k)}) := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
      ← mem_subsetFppBall]
    rw [Finset.ext_iff]
    constructor
    · intro h; refine ⟨fun u hu ↦ (h u).mpr hu, fun u hu huB ↦ hu.2 ((h u).mp huB)⟩
    · rintro ⟨h1, h2⟩ u
      refine ⟨fun huB ↦ ?_, fun huS ↦ h1 u huS⟩
      by_contra huS
      exact h2 u ⟨(mem_subsetFppBall.mp huB).1, huS⟩ huB
  rw [hset]
  have hmem_meas : ∀ u : DiscreteTorus d m, MeasurableSet
      {E : TorusEdge d m → ℝ |
        u ∈ U ∧ subsetTransmissionTime p α E U v u ≤ subsetDiscoveryTime p α E U v k} :=
    fun u ↦ by
      by_cases hu : u ∈ U
      · simp only [hu, true_and]
        exact measurableSet_le (measurable_subsetTransmissionTime p α U v u)
          (continuous_subsetDiscoveryTime p α U v k).measurable
      · simp [hu]
  exact MeasurableSet.inter
    (MeasurableSet.biInter (Finset.countable_toSet S) fun u _ ↦ hmem_meas u)
    (MeasurableSet.biInter (Finset.countable_toSet (U \ S)) fun u _ ↦ (hmem_meas u).compl)

theorem toReal_lintegral_measure_prodMk {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    {s : Set (α × β)} (hs : MeasurableSet s) :
    (∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂μ).toReal = ∫ x, (ν (Prod.mk x ⁻¹' s)).toReal ∂μ := by
  have h_int : Integrable (fun x ↦ (ν (Prod.mk x ⁻¹' s)).toReal) μ :=
    Integrable.of_bound
      ((measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable) 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  have h_eq := ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
  have h_congr : (∫⁻ x, ENNReal.ofReal (ν (Prod.mk x ⁻¹' s)).toReal ∂μ) =
      ∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂μ :=
    lintegral_congr fun _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [h_congr] at h_eq
  rw [← h_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

private lemma subset_increment_indep_and_exp_on_ball {d m : ℕ} [NeZero m] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (α : ℝ) {S U : Finset (DiscreteTorus d m)} (hSU : S ⊆ U)
    {v : DiscreteTorus d m} (hv : v ∈ S) (hlt : S.card < U.card)
    {A : Set (TorusEdge d m → ℝ)} (hA_meas : MeasurableSet A)
    (hA_inv : ∀ E₁ E₂ : TorusEdge d m → ℝ,
      (∀ e : TorusEdge d m, (∀ u ∈ e.1, u ∈ S) → E₁ e = E₂ e) → (E₁ ∈ A ↔ E₂ ∈ A))
    {t : ℝ} :
    (edgeSpaceMeasure d m).real
        ({E | E ∈ A ∧ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v (S.card - 1)) = S ∧
          t < cutRate p α S U *
            (subsetDiscoveryTime p α E U v S.card -
              subsetDiscoveryTime p α E U v (S.card - 1))}) =
      (edgeSpaceMeasure d m).real
        ({E | E ∈ A ∧ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v (S.card - 1)) = S}) *
        (expMeasure 1).real (Set.Ioi t) := by
  classical
  have hUS_ne : (U \ S).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_sdiff_of_subset hSU]; omega)
  let _ : Nonempty ↥(S ×ˢ (U \ S)) := (Finset.Nonempty.product ⟨v, hv⟩ hUS_ne).to_subtype
  let μin := Measure.pi fun _ : {e : TorusEdge d m // edgeInS S e} ↦ expMeasure 1
  let μcut := Measure.pi fun _ : ↥(S ×ˢ (U \ S)) ↦ expMeasure 1
  let μrem := Measure.pi fun _ : {e : TorusEdge d m // edgeRem S U e} ↦ expMeasure 1
  let _ : IsProbabilityMeasure μin := inferInstance
  let _ : IsProbabilityMeasure μcut := inferInstance
  let _ : IsProbabilityMeasure μrem := inferInstance
  let E_of_in : ({e : TorusEdge d m // edgeInS S e} → ℝ) → TorusEdge d m → ℝ :=
    fun f₁ e ↦ if h : edgeInS S e then f₁ ⟨e, h⟩ else 0
  let r : ↥(S ×ˢ (U \ S)) → ℝ := fun xy ↦ edgeNorm p (cutPairOfEdge S U xy) ^ (-α)
  have hr_pos : ∀ xy, 0 < r xy := fun xy ↦ by
    have hne : xy.1.1 ≠ xy.1.2 := fun heq ↦
      (Finset.mem_sdiff.mp (Finset.mem_product.mp xy.2).2).2
        (heq ▸ (Finset.mem_product.mp xy.2).1)
    dsimp [r]
    exact Real.rpow_pos_of_pos (by
      rw [edgeNorm_def, cutPairOfEdge_val]
      simpa [Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)) (-α)
  let c : ({e : TorusEdge d m // edgeInS S e} → ℝ) → ↥(S ×ˢ (U \ S)) → ℝ := fun f₁ xy ↦
    S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α (E_of_in f₁) S v) -
      subsetTransmissionTime p α (E_of_in f₁) S v xy.1.1
  have hc_nn : ∀ f₁ xy, (∀ e, 0 ≤ f₁ e) → 0 ≤ c f₁ xy := fun f₁ xy hf₁ ↦ by
    have hxS : xy.1.1 ∈ S := (Finset.mem_product.mp xy.2).1
    exact sub_nonneg.mpr (Finset.le_sup' (subsetTransmissionTime p α (E_of_in f₁) S v) hxS)
  let incr : ({e : TorusEdge d m // edgeInS S e} → ℝ) → (↥(S ×ˢ (U \ S)) → ℝ) → ℝ :=
    fun f₁ f₂ ↦ (∑ xy : ↥(S ×ˢ (U \ S)), r xy) *
      Finset.univ.inf' Finset.univ_nonempty fun xy : ↥(S ×ˢ (U \ S)) ↦ f₂ xy / r xy - c f₁ xy
  have hcut_sum : (∑ xy : ↥(S ×ˢ (U \ S)), r xy) = cutRate p α S U :=
    (cutRate_eq_sum_prod p α S U).symm
  have hcongr_in : ∀ (f₁ : {e : TorusEdge d m // edgeInS S e} → ℝ)
      (f₂ : ↥(S ×ˢ (U \ S)) → ℝ) (f₃ : {e : TorusEdge d m // edgeRem S U e} → ℝ),
      ∀ e : TorusEdge d m, (∀ u ∈ e.1, u ∈ S) →
        (threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃) e = E_of_in f₁ e := by
    intro f₁ f₂ f₃ e he
    have h1 : edgeInS S e := he
    have he1 : (threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃) e = f₁ ⟨e, h1⟩ := by
      have := threeWayEdgeConfigEquiv_apply_left_left S U
        ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) ⟨e, h1⟩
      simpa using this.symm
    rw [he1]
    simp [E_of_in, h1]
  let B₁ : Set (TorusEdge d m → ℝ) :=
    {E | E ∈ A ∧ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v (S.card - 1)) = S}
  let B₂ : Set (TorusEdge d m → ℝ) :=
    {E | E ∈ A ∧ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v (S.card - 1)) = S ∧
      t < cutRate p α S U *
        (subsetDiscoveryTime p α E U v S.card - subsetDiscoveryTime p α E U v (S.card - 1))}
  have hB₁_meas : MeasurableSet B₁ :=
    hA_meas.inter (measurableSet_subsetFppBall_eq p α U S v (S.card - 1))
  have hB₂_meas : MeasurableSet B₂ := by
    have hset : B₂ = B₁ ∩ {E | t < cutRate p α S U *
        (subsetDiscoveryTime p α E U v S.card - subsetDiscoveryTime p α E U v (S.card - 1))} := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, B₁, B₂]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    rw [hset]
    exact hB₁_meas.inter (measurableSet_lt measurable_const (measurable_const.mul
      ((continuous_subsetDiscoveryTime p α U v S.card).measurable.sub
        (continuous_subsetDiscoveryTime p α U v (S.card - 1)).measurable)))
  let mp := measurePreserving_threeWayEdgeConfigEquiv S U
  have hae_good : ∀ᵐ z ∂((μin.prod μcut).prod μrem),
      (∀ e, 0 ≤ z.1.1 e) ∧ (∀ xy, 0 ≤ z.1.2 xy) ∧ (∀ e, 0 ≤ z.2 e) ∧
        Set.InjOn (subsetTransmissionTime p α ((threeWayEdgeConfigEquiv S U).symm z) U v) U := by
    have hae_edge : ∀ᵐ E ∂edgeSpaceMeasure d m,
        (∀ e : TorusEdge d m, 0 ≤ E e) ∧
          Set.InjOn (subsetTransmissionTime p α E U v) U := by
      filter_upwards [ae_edgeSpaceMeasure_pos, ae_injOn_subsetTransmissionTime_edgeSpace hp α] with
        E hE_pos hE_inj
      exact ⟨fun e ↦ (hE_pos e).le, hE_inj U v (hSU hv)⟩
    refine (mp.symm.quasiMeasurePreserving.ae hae_edge).mono fun z hpair ↦ ?_
    have hE_nn : ∀ e : TorusEdge d m, 0 ≤ (threeWayEdgeConfigEquiv S U).symm z e := hpair.1
    refine ⟨fun e ↦ ?_, fun xy ↦ ?_, fun e ↦ ?_, hpair.2⟩
    · have h1 := threeWayEdgeConfigEquiv_apply_left_left S U
        ((threeWayEdgeConfigEquiv S U).symm z) e
      rw [MeasurableEquiv.apply_symm_apply] at h1
      exact le_trans (hE_nn e.1) (le_of_eq h1.symm)
    · have h2 := threeWayEdgeConfigEquiv_apply_left_right S U
        ((threeWayEdgeConfigEquiv S U).symm z) xy
      rw [MeasurableEquiv.apply_symm_apply] at h2
      exact le_trans (hE_nn ((cutEdgeEquiv S U).symm xy).1) (le_of_eq h2.symm)
    · have h3 := threeWayEdgeConfigEquiv_apply_right S U
        ((threeWayEdgeConfigEquiv S U).symm z) e
      rw [MeasurableEquiv.apply_symm_apply] at h3
      exact le_trans (hE_nn e.1) (le_of_eq h3.symm)
  have hmeas_E_in : Measurable E_of_in :=
    measurable_pi_iff.mpr fun e ↦ by
      dsimp [E_of_in]; split_ifs with h
      · exact measurable_pi_apply (⟨e, h⟩ : {e : TorusEdge d m // edgeInS S e})
      · exact measurable_const
  have hc_meas : ∀ xy, Measurable (fun f₁ ↦ c f₁ xy) := fun xy ↦ by
    dsimp [c]
    have hsup_meas : Measurable (fun f₁ ↦
        S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α (E_of_in f₁) S v)) := by
      let _ : Nonempty ↥S := ⟨⟨v, hv⟩⟩
      have hsub_sup : (fun f₁ ↦ S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α (E_of_in f₁) S v)) =
          fun f₁ ↦ Finset.univ.sup' Finset.univ_nonempty fun u : ↥S ↦
            subsetTransmissionTime p α (E_of_in f₁) S v u.1 := by
        ext f₁
        exact le_antisymm
          (Finset.sup'_le _ _ fun u hu ↦ Finset.le_sup'
            (fun w : ↥S ↦ subsetTransmissionTime p α (E_of_in f₁) S v w.1)
            (Finset.mem_univ ⟨u, hu⟩))
          (Finset.sup'_le _ _ fun u _ ↦ Finset.le_sup'
            (subsetTransmissionTime p α (E_of_in f₁) S v) u.2)
      have hciSup : (fun f₁ ↦ Finset.univ.sup' Finset.univ_nonempty fun u : ↥S ↦
            subsetTransmissionTime p α (E_of_in f₁) S v u.1) =
          fun f₁ ↦ ⨆ u : ↥S, subsetTransmissionTime p α (E_of_in f₁) S v u.1 := by
        ext f₁; exact Finset.sup'_univ_eq_ciSup _
      rw [hsub_sup, hciSup]
      exact Measurable.iSup fun u ↦
        (continuous_subsetTransmissionTime p α S v u.1).measurable.comp hmeas_E_in
    exact hsup_meas.sub
      ((continuous_subsetTransmissionTime p α S v xy.1.1).measurable.comp hmeas_E_in)
  have hA_in : MeasurableSet {f₁ | E_of_in f₁ ∈ A} := hA_meas.preimage hmeas_E_in
  have hB₁_prob : (edgeSpaceMeasure d m).real B₁ =
      ∫ f₁, (if E_of_in f₁ ∈ A then
        Real.exp (-∑ xy : ↥(S ×ˢ (U \ S)), r xy * c f₁ xy) else 0) ∂μin := by
    rw [← mp.symm.measureReal_preimage hB₁_meas.nullMeasurableSet]
    have hpre_ae : ((threeWayEdgeConfigEquiv S U).symm ⁻¹' B₁) =ᵐ[(μin.prod μcut).prod μrem]
        {z | E_of_in z.1.1 ∈ A ∧ ∀ xy : ↥(S ×ˢ (U \ S)), r xy * c z.1.1 xy < z.1.2 xy} := by
      filter_upwards [hae_good] with z ⟨hf₁, hf₂, hf₃, hinj⟩
      rcases z with ⟨⟨f₁, f₂⟩, f₃⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B₁]
      rw [hA_inv _ (E_of_in f₁) (hcongr_in f₁ f₂ f₃)]
      exact and_congr_right fun _ ↦
        subset_edge_partition_split hp α hSU hv f₁ f₂ f₃ hf₁ hf₂ hf₃ hinj
    rw [measureReal_congr hpre_ae]
    have hset_prod : {z : (({e : TorusEdge d m // edgeInS S e} → ℝ) × (↥(S ×ˢ (U \ S)) → ℝ)) ×
          ({e : TorusEdge d m // edgeRem S U e} → ℝ) |
          E_of_in z.1.1 ∈ A ∧ ∀ xy, r xy * c z.1.1 xy < z.1.2 xy} =
        {p : ({e : TorusEdge d m // edgeInS S e} → ℝ) × (↥(S ×ˢ (U \ S)) → ℝ) |
          E_of_in p.1 ∈ A ∧ ∀ xy, r xy * c p.1 xy < p.2 xy} ×ˢ Set.univ := by
      ext z; simp
    rw [hset_prod, measureReal_prod_prod, probReal_univ, mul_one]
    have hset_meas : MeasurableSet {q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
        (↥(S ×ˢ (U \ S)) → ℝ) | E_of_in q.1 ∈ A ∧ ∀ xy, r xy * c q.1 xy < q.2 xy} := by
      have heq : {q : ({e : TorusEdge d m // edgeInS S e} → ℝ) × (↥(S ×ˢ (U \ S)) → ℝ) |
          E_of_in q.1 ∈ A ∧ ∀ xy, r xy * c q.1 xy < q.2 xy} =
          ({f₁ | E_of_in f₁ ∈ A} ×ˢ Set.univ) ∩
            ⋂ xy : ↥(S ×ˢ (U \ S)), {q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
              (↥(S ×ˢ (U \ S)) → ℝ) | r xy * c q.1 xy < q.2 xy} := by
        ext q
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Set.mem_univ _⟩, Set.mem_iInter.mpr h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, Set.mem_iInter.mp h2⟩
      rw [heq]
      refine (hA_in.prod MeasurableSet.univ).inter (MeasurableSet.iInter fun xy ↦ ?_)
      have hsnd : Measurable (fun q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
          (↥(S ×ˢ (U \ S)) → ℝ) ↦ q.2 xy) :=
        (measurable_pi_apply xy : Measurable fun w : ↥(S ×ˢ (U \ S)) → ℝ ↦ w xy).comp measurable_snd
      exact measurableSet_lt (measurable_const.mul ((hc_meas xy).comp measurable_fst)) hsnd
    rw [measureReal_def, Measure.prod_apply hset_meas,
      toReal_lintegral_measure_prodMk μin μcut hset_meas]
    refine integral_congr_ae ?_
    have hae_in : ∀ᵐ f₁ ∂μin, ∀ e, 0 ≤ f₁ e :=
      expMeasure_one_ae_pos_all.mono fun _ hf e ↦ (hf e).le
    filter_upwards [hae_in] with f₁ hf₁
    have hslice_eq : Prod.mk f₁ ⁻¹' {q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
        (↥(S ×ˢ (U \ S)) → ℝ) | E_of_in q.1 ∈ A ∧ ∀ xy, r xy * c q.1 xy < q.2 xy} =
        if E_of_in f₁ ∈ A then {w | ∀ xy, r xy * c f₁ xy < w xy} else ∅ := by
      ext w; by_cases h : E_of_in f₁ ∈ A <;> simp [h]
    rw [hslice_eq]
    split_ifs with h
    · have hmap := pi_restrict_cut_map_min_scaled hr_pos (fun xy ↦ hc_nn f₁ xy hf₁)
      have h_univ := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hmap
      have hci : (fun w : ↥(S ×ˢ (U \ S)) → ℝ ↦ (∑ xy, r xy) *
            Finset.univ.inf' Finset.univ_nonempty fun xy ↦ w xy / r xy - c f₁ xy) =
          fun w ↦ (∑ xy, r xy) * ⨅ xy, (w xy / r xy - c f₁ xy) := by
        ext w; exact congrArg ((∑ xy, r xy) * ·) (Finset.inf'_univ_eq_ciInf _)
      have hmeas_w : Measurable (fun w : ↥(S ×ˢ (U \ S)) → ℝ ↦
          (∑ xy, r xy) * Finset.univ.inf' Finset.univ_nonempty fun xy ↦ w xy / r xy - c f₁ xy) := by
        rw [hci]
        refine measurable_const.mul (Measurable.iInf fun xy ↦ ?_)
        exact ((measurable_pi_apply xy : Measurable fun w : ↥(S ×ˢ (U \ S)) → ℝ ↦ w xy).div_const
          (r xy)).sub measurable_const
      rw [Measure.map_apply hmeas_w MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_apply, smul_eq_mul,
        measure_univ, mul_one] at h_univ
      rw [h_univ, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    · simp
  have hB₂_prob : (edgeSpaceMeasure d m).real B₂ =
      (∫ f₁, (if E_of_in f₁ ∈ A then
        Real.exp (-∑ xy : ↥(S ×ˢ (U \ S)), r xy * c f₁ xy) else 0) ∂μin) *
        (expMeasure 1).real (Set.Ioi t) := by
    rw [← mp.symm.measureReal_preimage hB₂_meas.nullMeasurableSet]
    have hpre_ae : ((threeWayEdgeConfigEquiv S U).symm ⁻¹' B₂) =ᵐ[(μin.prod μcut).prod μrem]
        {z | E_of_in z.1.1 ∈ A ∧ (∀ xy : ↥(S ×ˢ (U \ S)), r xy * c z.1.1 xy < z.1.2 xy) ∧
          t < incr z.1.1 z.1.2} := by
      filter_upwards [hae_good] with z ⟨hf₁, hf₂, hf₃, hinj⟩
      rcases z with ⟨⟨f₁, f₂⟩, f₃⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B₂]
      rw [hA_inv _ (E_of_in f₁) (hcongr_in f₁ f₂ f₃)]
      refine and_congr_right fun _ ↦ ?_
      have hE_nn : ∀ e : TorusEdge d m,
          0 ≤ (threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃) e :=
        threeWayEdgeConfigEquiv_symm_nonneg S U hf₁ hf₂ hf₃
      have hcongr_st : ∀ x,
          subsetTransmissionTime p α ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) S v x =
            subsetTransmissionTime p α (E_of_in f₁) S v x :=
        fun x ↦ subsetTransmissionTime_congr_edges p α (hcongr_in f₁ f₂ f₃) v x
      have hsup_eq :
          S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α
            ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) S v) =
            S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α (E_of_in f₁) S v) :=
        Finset.sup'_congr ⟨v, hv⟩ rfl fun u _ ↦ hcongr_st u
      have heq_w : ∀ xy : ↥(S ×ˢ (U \ S)),
          pairWeight p α ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) xy.1.1 xy.1.2 -
            (S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α
              ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) S v) -
              subsetTransmissionTime p α
                ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) S v xy.1.1) =
          edgeNorm p (cutPairOfEdge S U xy) ^ α * (f₂ xy - r xy * c f₁ xy) := fun xy ↦ by
        have hf2_eq : ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃))
            (cutPairOfEdge S U xy) = f₂ xy := by
          have := threeWayEdgeConfigEquiv_apply_left_right S U
            ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) xy
          simpa [cutPairOfEdge] using this.symm
        have hr_mul : edgeNorm p (cutPairOfEdge S U xy) ^ α * r xy = 1 := by
          have hne : xy.1.1 ≠ xy.1.2 := fun heq ↦
            (Finset.mem_sdiff.mp (Finset.mem_product.mp xy.2).2).2
              (heq ▸ (Finset.mem_product.mp xy.2).1)
          have hn_pos : 0 < edgeNorm p (cutPairOfEdge S U xy) := by
            rw [edgeNorm_def, cutPairOfEdge_val]
            simpa [Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)
          dsimp [r]; rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
        rw [edgeWeight_cutPairOfEdge, hf2_eq, hsup_eq, hcongr_st]
        dsimp [c]
        calc edgeNorm p (cutPairOfEdge S U xy) ^ α * f₂ xy -
              (S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α (E_of_in f₁) S v) -
                subsetTransmissionTime p α (E_of_in f₁) S v xy.1.1)
            = edgeNorm p (cutPairOfEdge S U xy) ^ α * f₂ xy -
                (edgeNorm p (cutPairOfEdge S U xy) ^ α * r xy) * c f₁ xy := by
              rw [hr_mul, one_mul]
          _ = edgeNorm p (cutPairOfEdge S U xy) ^ α * (f₂ xy - r xy * c f₁ xy) := by ring
      have hinf_prod_eq :
          ((S ×ˢ (U \ S)).inf' (Finset.Nonempty.product ⟨v, hv⟩ hUS_ne) fun xy ↦
            pairWeight p α ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) xy.1 xy.2 -
              (S.sup' ⟨v, hv⟩ (subsetTransmissionTime p α
                ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) S v) -
                subsetTransmissionTime p α
                  ((threeWayEdgeConfigEquiv S U).symm ((f₁, f₂), f₃)) S v xy.1)) =
          Finset.univ.inf' Finset.univ_nonempty fun xy : ↥(S ×ˢ (U \ S)) ↦
            edgeNorm p (cutPairOfEdge S U xy) ^ α * (f₂ xy - r xy * c f₁ xy) := by
        refine le_antisymm ?_ ?_
        · refine Finset.le_inf' _ _ fun xy _ ↦ le_of_le_of_eq (Finset.inf'_le _ xy.2) (heq_w xy)
        · refine Finset.le_inf' _ _ fun pxy hpxy ↦ le_of_le_of_eq
            (Finset.inf'_le _ (Finset.mem_univ (⟨pxy, hpxy⟩ : ↥(S ×ˢ (U \ S)))))
            (heq_w ⟨pxy, hpxy⟩).symm
      have hmin_eq :
          (Finset.univ.inf' Finset.univ_nonempty fun xy : ↥(S ×ˢ (U \ S)) ↦
            f₂ xy / r xy - c f₁ xy) =
          Finset.univ.inf' Finset.univ_nonempty fun xy : ↥(S ×ˢ (U \ S)) ↦
            edgeNorm p (cutPairOfEdge S U xy) ^ α * (f₂ xy - r xy * c f₁ xy) := by
        refine Finset.inf'_congr Finset.univ_nonempty rfl fun xy _ ↦ ?_
        have hne : xy.1.1 ≠ xy.1.2 := fun heq ↦
          (Finset.mem_sdiff.mp (Finset.mem_product.mp xy.2).2).2
            (heq ▸ (Finset.mem_product.mp xy.2).1)
        have hn_pos : 0 < edgeNorm p (cutPairOfEdge S U xy) := by
          rw [edgeNorm_def, cutPairOfEdge_val]
          simpa [Sym2.lift_mk] using torusNorm_pos_of_ne_zero hp (sub_ne_zero.mpr hne)
        dsimp [r]
        rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
        have hr_mul : edgeNorm p (cutPairOfEdge S U xy) ^ α *
            edgeNorm p (cutPairOfEdge S U xy) ^ (-α) = 1 := by
          rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
        calc f₂ xy * edgeNorm p (cutPairOfEdge S U xy) ^ α - c f₁ xy
            = edgeNorm p (cutPairOfEdge S U xy) ^ α * f₂ xy -
                (edgeNorm p (cutPairOfEdge S U xy) ^ α *
                  edgeNorm p (cutPairOfEdge S U xy) ^ (-α)) * c f₁ xy := by
              rw [hr_mul, one_mul, mul_comm (f₂ xy)]
          _ = edgeNorm p (cutPairOfEdge S U xy) ^ α *
                (f₂ xy - edgeNorm p (cutPairOfEdge S U xy) ^ (-α) * c f₁ xy) := by ring
      have hincr_eq : incr f₁ f₂ = cutRate p α S U *
          (Finset.univ.inf' Finset.univ_nonempty fun xy : ↥(S ×ˢ (U \ S)) ↦
            edgeNorm p (cutPairOfEdge S U xy) ^ α * (f₂ xy - r xy * c f₁ xy)) := by
        change (∑ xy, r xy) * (Finset.univ.inf' Finset.univ_nonempty fun xy ↦
            f₂ xy / r xy - c f₁ xy) = _
        rw [hcut_sum, hmin_eq]
      constructor
      · rintro ⟨hball, hgt⟩
        have hcond := (subset_edge_partition_split hp α hSU hv f₁ f₂ f₃ hf₁ hf₂ hf₃ hinj).mp hball
        refine ⟨hcond, ?_⟩
        have hstep :=
          subsetDiscoveryTime_next_sub_eq_of_subsetFppBall_eq hE_nn hSU hv hlt hinj hball
        rw [hstep, hinf_prod_eq] at hgt
        rwa [hincr_eq]
      · rintro ⟨hcond, hgt⟩
        have hball := (subset_edge_partition_split hp α hSU hv f₁ f₂ f₃ hf₁ hf₂ hf₃ hinj).mpr hcond
        refine ⟨hball, ?_⟩
        have hstep :=
          subsetDiscoveryTime_next_sub_eq_of_subsetFppBall_eq hE_nn hSU hv hlt hinj hball
        rw [hstep, hinf_prod_eq]
        rwa [← hincr_eq]
    rw [measureReal_congr hpre_ae]
    have hset_prod : {z : (({e : TorusEdge d m // edgeInS S e} → ℝ) × (↥(S ×ˢ (U \ S)) → ℝ)) ×
          ({e : TorusEdge d m // edgeRem S U e} → ℝ) |
          E_of_in z.1.1 ∈ A ∧ (∀ xy, r xy * c z.1.1 xy < z.1.2 xy) ∧ t < incr z.1.1 z.1.2} =
        {p : ({e : TorusEdge d m // edgeInS S e} → ℝ) × (↥(S ×ˢ (U \ S)) → ℝ) |
          E_of_in p.1 ∈ A ∧ (∀ xy, r xy * c p.1 xy < p.2 xy) ∧ t < incr p.1 p.2} ×ˢ Set.univ := by
      ext z; simp
    rw [hset_prod, measureReal_prod_prod, probReal_univ, mul_one]
    have hincr_meas : Measurable (fun q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
        (↥(S ×ˢ (U \ S)) → ℝ) ↦ incr q.1 q.2) := by
      have hciInf : (fun q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
          (↥(S ×ˢ (U \ S)) → ℝ) ↦ incr q.1 q.2) =
          fun q ↦ (∑ xy, r xy) * ⨅ xy : ↥(S ×ˢ (U \ S)), (q.2 xy / r xy - c q.1 xy) := by
        ext q
        dsimp [incr]
        exact congrArg ((∑ xy, r xy) * ·) (Finset.inf'_univ_eq_ciInf _)
      rw [hciInf]
      refine measurable_const.mul (Measurable.iInf fun xy ↦ ?_)
      have h1 : Measurable (fun q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
          (↥(S ×ˢ (U \ S)) → ℝ) ↦ q.2 xy / r xy) :=
        ((measurable_pi_apply xy : Measurable fun w : ↥(S ×ˢ (U \ S)) → ℝ ↦ w xy).comp
          measurable_snd).div_const (r xy)
      exact h1.sub ((hc_meas xy).comp measurable_fst)
    have hset_meas : MeasurableSet {q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
        (↥(S ×ˢ (U \ S)) → ℝ) |
        E_of_in q.1 ∈ A ∧ (∀ xy, r xy * c q.1 xy < q.2 xy) ∧ t < incr q.1 q.2} := by
      have heq : {q : ({e : TorusEdge d m // edgeInS S e} → ℝ) × (↥(S ×ˢ (U \ S)) → ℝ) |
          E_of_in q.1 ∈ A ∧ (∀ xy, r xy * c q.1 xy < q.2 xy) ∧ t < incr q.1 q.2} =
          ({f₁ | E_of_in f₁ ∈ A} ×ˢ Set.univ) ∩
            ((⋂ xy : ↥(S ×ˢ (U \ S)), {q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
                (↥(S ×ˢ (U \ S)) → ℝ) | r xy * c q.1 xy < q.2 xy}) ∩
              {q | t < incr q.1 q.2}) := by
        ext q
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, Set.mem_univ _⟩, Set.mem_iInter.mpr h2, h3⟩
        · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, Set.mem_iInter.mp h2, h3⟩
      rw [heq]
      refine (hA_in.prod MeasurableSet.univ).inter
        ((MeasurableSet.iInter fun xy ↦ ?_).inter (measurableSet_lt measurable_const hincr_meas))
      have hsnd : Measurable (fun q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
          (↥(S ×ˢ (U \ S)) → ℝ) ↦ q.2 xy) :=
        (measurable_pi_apply xy : Measurable fun w : ↥(S ×ˢ (U \ S)) → ℝ ↦ w xy).comp measurable_snd
      exact measurableSet_lt (measurable_const.mul ((hc_meas xy).comp measurable_fst)) hsnd
    rw [measureReal_def, Measure.prod_apply hset_meas,
      toReal_lintegral_measure_prodMk μin μcut hset_meas, ← integral_mul_const]
    refine integral_congr_ae ?_
    have hae_in : ∀ᵐ f₁ ∂μin, ∀ e, 0 ≤ f₁ e :=
      expMeasure_one_ae_pos_all.mono fun _ hf e ↦ (hf e).le
    filter_upwards [hae_in] with f₁ hf₁
    have hslice_eq : Prod.mk f₁ ⁻¹' {q : ({e : TorusEdge d m // edgeInS S e} → ℝ) ×
        (↥(S ×ˢ (U \ S)) → ℝ) |
        E_of_in q.1 ∈ A ∧ (∀ xy, r xy * c q.1 xy < q.2 xy) ∧ t < incr q.1 q.2} =
        if E_of_in f₁ ∈ A then
          {w | ∀ xy, r xy * c f₁ xy < w xy} ∩ {w | t < incr f₁ w} else ∅ := by
      ext w; by_cases h : E_of_in f₁ ∈ A <;> simp [h]
    rw [hslice_eq]
    split_ifs with h
    · have hmap := pi_restrict_cut_map_min_scaled hr_pos (fun xy ↦ hc_nn f₁ xy hf₁)
      have h_Ioi := congrArg (fun ν : Measure ℝ ↦ ν (Set.Ioi t)) hmap
      have hci : (fun w : ↥(S ×ˢ (U \ S)) → ℝ ↦ incr f₁ w) =
          fun w ↦ (∑ xy, r xy) * ⨅ xy, (w xy / r xy - c f₁ xy) := by
        ext w; dsimp [incr]; exact congrArg ((∑ xy, r xy) * ·) (Finset.inf'_univ_eq_ciInf _)
      have hmeas_w : Measurable (fun w : ↥(S ×ˢ (U \ S)) → ℝ ↦ incr f₁ w) := by
        rw [hci]
        refine measurable_const.mul (Measurable.iInf fun xy ↦ ?_)
        exact ((measurable_pi_apply xy : Measurable fun w : ↥(S ×ˢ (U \ S)) → ℝ ↦ w xy).div_const
          (r xy)).sub measurable_const
      rw [Measure.map_apply hmeas_w measurableSet_Ioi,
        Measure.restrict_apply (hmeas_w measurableSet_Ioi), Set.inter_comm, smul_apply,
        smul_eq_mul] at h_Ioi
      have hpre_eq : {w | ∀ xy, r xy * c f₁ xy < w xy} ∩ (incr f₁ ⁻¹' Set.Ioi t) =
          {w | ∀ xy, r xy * c f₁ xy < w xy} ∩ {w | t < incr f₁ w} := rfl
      rw [← hpre_eq, h_Ioi, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), measureReal_def]
    · simp
  rw [hB₁_prob, hB₂_prob]

theorem ae_ball_subset_univ_card {d m : ℕ} [NeZero m] {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    (U : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m) (hv : v ∈ U)
    {k : ℕ} (hk : k < U.card) :
    ∀ᵐ E ∂edgeSpaceMeasure d m,
      let S := subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k)
      v ∈ S ∧ S ⊆ U ∧ S.card = k + 1 := by
  filter_upwards [ae_edgeSpaceMeasure_pos, ae_injOn_subsetTransmissionTime_edgeSpace hp α] with
    E hE_pos hE_inj
  have hE_nn : ∀ e, 0 ≤ E e := fun e ↦ (hE_pos e).le
  have hcard := card_subsetFppBall_eq_of_injOn hE_nn (hE_inj U v hv) hk
  have hsub : subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) ⊆ U := fun u hu ↦
    (mem_subsetFppBall.mp hu).1
  have hv_mem : v ∈ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) := by
    rw [mem_subsetFppBall]
    exact ⟨hv, (subsetTransmissionTime_self hE_nn U v).le.trans
      (subsetDiscoveryTime_nonneg p α E U v k)⟩
  exact ⟨hv_mem, hsub, hcard⟩

/-- Rescaled `j`-th exploration increment restricted to a vertex subset `U`. -/
noncomputable def subsetExplorationIncrement {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (U : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m)
    (j : ℕ) : ℝ :=
  cutRate p α (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v j)) U *
    (subsetDiscoveryTime p α E U v (j + 1) - subsetDiscoveryTime p α E U v j)

theorem subsetExplorationIncrement_def {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (U : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m)
    (j : ℕ) :
    subsetExplorationIncrement p α E U v j =
      cutRate p α (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v j)) U *
        (subsetDiscoveryTime p α E U v (j + 1) - subsetDiscoveryTime p α E U v j) := by rfl

theorem measurable_subsetExplorationIncrement {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (U : Finset (DiscreteTorus d m)) (v : DiscreteTorus d m) (j : ℕ) :
    Measurable (fun E : TorusEdge d m → ℝ ↦ subsetExplorationIncrement p α E U v j) := by
  have hball_meas : ∀ S : Finset (DiscreteTorus d m),
      MeasurableSet {E : TorusEdge d m → ℝ |
        subsetFppBall p α E U v (subsetDiscoveryTime p α E U v j) = S} :=
    fun S ↦ measurableSet_subsetFppBall_eq p α U S v j
  have hrate_meas : Measurable (fun E : TorusEdge d m → ℝ ↦
      cutRate p α (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v j)) U) := by
    have hrate_eq : (fun E : TorusEdge d m → ℝ ↦
        cutRate p α (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v j)) U) =
        fun E ↦ ∑ S ∈ U.powerset,
          if subsetFppBall p α E U v (subsetDiscoveryTime p α E U v j) = S then
            cutRate p α S U else 0 := by
      ext E
      have hmem : subsetFppBall p α E U v (subsetDiscoveryTime p α E U v j) ∈ U.powerset :=
        Finset.mem_powerset.mpr fun _ hu ↦ (mem_subsetFppBall.mp hu).1
      rw [Finset.sum_eq_single (subsetFppBall p α E U v (subsetDiscoveryTime p α E U v j))
        (fun S _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd hmem hnot)]
      simp
    rw [hrate_eq]
    exact Finset.measurable_sum _ fun S _ ↦ Measurable.ite (hball_meas S) measurable_const
      measurable_const
  exact hrate_meas.mul ((continuous_subsetDiscoveryTime p α U v (j + 1)).measurable.sub
    (continuous_subsetDiscoveryTime p α U v j).measurable)

theorem subset_explorationIncrement_joint_cdf {d m : ℕ} [NeZero m] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (α : ℝ) {U : Finset (DiscreteTorus d m)} {v : DiscreteTorus d m} (hv : v ∈ U) :
    ∀ (k : ℕ), k < U.card →
      ∀ (x : Fin k → ℝ),
        (edgeSpaceMeasure d m).real {E | ∀ j : Fin k,
          subsetExplorationIncrement p α E U v j.1 ≤ x j} =
          ∏ j : Fin k, cdf (expMeasure 1) (x j) := by
  let Z : ℕ → (TorusEdge d m → ℝ) → ℝ := fun j E ↦ subsetExplorationIncrement p α E U v j
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ measurable_subsetExplorationIncrement p α U v j
  intro k hk x
  induction k with
  | zero =>
    have hset : {E : TorusEdge d m → ℝ | ∀ j : Fin 0, Z j.1 E ≤ x j} = Set.univ := by
      ext E; simp
    rw [hset, probReal_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    let x' : Fin k → ℝ := fun j ↦ x j.castSucc
    have hk_lt : k < U.card := Nat.lt_of_succ_lt hk
    let A : Set (TorusEdge d m → ℝ) := {E | ∀ j : Fin k, Z j.1 E ≤ x' j}
    have hA_meas : MeasurableSet A := by
      have heq : A = ⋂ j : Fin k, {E | Z j.1 E ≤ x' j} := by ext E; simp [A]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ measurableSet_le (hZ_meas j.1) measurable_const
    let last := Fin.last k
    have hsplit : {E | ∀ j : Fin (k + 1), Z j.1 E ≤ x j} =
        A \ {E | E ∈ A ∧ x last < Z k E} := by
      ext E; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, A, x', last, Fin.forall_fin_succ']
      constructor
      · intro ⟨h1, h2⟩; exact ⟨h1, fun ⟨_, hgt⟩ ↦ hgt.not_ge h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, not_lt.mp fun hgt ↦ h2 ⟨h1, hgt⟩⟩
    have hsub_A : {E | E ∈ A ∧ x last < Z k E} ⊆ A := fun _ h ↦ h.1
    have hdiff_eq : (edgeSpaceMeasure d m).real (A \ {E | E ∈ A ∧ x last < Z k E}) =
        (edgeSpaceMeasure d m).real A -
          (edgeSpaceMeasure d m).real {E | E ∈ A ∧ x last < Z k E} :=
      measureReal_sdiff hsub_A (hA_meas.inter (measurableSet_lt measurable_const (hZ_meas k)))
    rw [hsplit, hdiff_eq]
    have hA_prod : (edgeSpaceMeasure d m).real A = ∏ j : Fin k, cdf (expMeasure 1) (x' j) :=
      ih hk_lt x'
    have hgt_prod : (edgeSpaceMeasure d m).real {E | E ∈ A ∧ x last < Z k E} =
        (edgeSpaceMeasure d m).real A * (expMeasure 1).real (Set.Ioi (x last)) := by
      let F := (U.powersetCard (k + 1)).filter fun S ↦ v ∈ S
      have hdisj : (F : Set (Finset (DiscreteTorus d m))).PairwiseDisjoint fun S ↦
          {E | E ∈ A ∧ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S} := by
        intro S₁ _ S₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro E ⟨_, h1⟩ ⟨_, h2⟩
        exact hne (h1.symm.trans h2)
      have hae_cover1 : {E | E ∈ A ∧ x last < Z k E} =ᵐ[edgeSpaceMeasure d m]
          ⋃ S ∈ F, {E | E ∈ A ∧
            subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S ∧
            x last < cutRate p α S U *
              (subsetDiscoveryTime p α E U v (k + 1) - subsetDiscoveryTime p α E U v k)} := by
        filter_upwards [ae_ball_subset_univ_card hp α U v hv hk_lt] with E ⟨hvS, hSU, hcard⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powersetCard,
          F]
        constructor
        · rintro ⟨hEA, hZ⟩
          refine ⟨subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k), ⟨⟨hSU, hcard⟩, hvS⟩,
            hEA, rfl, ?_⟩
          simpa [Z, subsetExplorationIncrement] using hZ
        · rintro ⟨S, ⟨⟨_, _⟩, _⟩, hEA, rfl, hZ⟩
          exact ⟨hEA, by simpa [Z, subsetExplorationIncrement] using hZ⟩
      have hae_cover2 : A =ᵐ[edgeSpaceMeasure d m]
          ⋃ S ∈ F, {E | E ∈ A ∧
            subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S} := by
        filter_upwards [ae_ball_subset_univ_card hp α U v hv hk_lt] with E ⟨hvS, hSU, hcard⟩
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powersetCard,
          F]
        constructor
        · intro hEA
          exact ⟨subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k), ⟨⟨hSU, hcard⟩, hvS⟩,
            hEA, rfl⟩
        · rintro ⟨S, _, hEA, _⟩; exact hEA
      have hsum1 : (edgeSpaceMeasure d m).real {E | E ∈ A ∧ x last < Z k E} =
          ∑ S ∈ F, (edgeSpaceMeasure d m).real
            {E | E ∈ A ∧ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S ∧
              x last < cutRate p α S U *
                (subsetDiscoveryTime p α E U v (k + 1) - subsetDiscoveryTime p α E U v k)} := by
        rw [measureReal_congr hae_cover1]
        have hdisj2 : (F : Set (Finset (DiscreteTorus d m))).PairwiseDisjoint fun S ↦
            {E | E ∈ A ∧ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S ∧
              x last < cutRate p α S U *
                (subsetDiscoveryTime p α E U v (k + 1) - subsetDiscoveryTime p α E U v k)} := by
          intro S₁ h₁ S₂ h₂ hne
          rw [Function.onFun, Set.disjoint_left]
          rintro E ⟨_, hS₁, _⟩ ⟨_, hS₂, _⟩
          exact hne (hS₁.symm.trans hS₂)
        exact measureReal_biUnion_finset hdisj2 fun S _ ↦
          hA_meas.inter ((measurableSet_subsetFppBall_eq p α U S v k).inter
            (measurableSet_lt measurable_const (measurable_const.mul
              ((continuous_subsetDiscoveryTime p α U v (k + 1)).measurable.sub
                (continuous_subsetDiscoveryTime p α U v k).measurable))))
      have hsum2 : (edgeSpaceMeasure d m).real A =
          ∑ S ∈ F, (edgeSpaceMeasure d m).real
            {E | E ∈ A ∧ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S} := by
        rw [measureReal_congr hae_cover2]
        exact measureReal_biUnion_finset hdisj fun S _ ↦
          hA_meas.inter (measurableSet_subsetFppBall_eq p α U S v k)
      rw [hsum1, hsum2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hSF ↦ ?_
      have hSU : S ⊆ U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSF).1).1
      have hS_card : S.card = k + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSF).1).2
      have hvS : v ∈ S := (Finset.mem_filter.mp hSF).2
      have hSk_sub : k = S.card - 1 := by omega
      have hk1 : k + 1 = S.card := hS_card.symm
      let Z_S : ℕ → (TorusEdge d m → ℝ) → ℝ := fun j E ↦
        cutRate p α (subsetFppBall p α E S v (subsetDiscoveryTime p α E S v j)) U *
          (subsetDiscoveryTime p α E S v (j + 1) - subsetDiscoveryTime p α E S v j)
      let A_S : Set (TorusEdge d m → ℝ) := {E | ∀ j : Fin k, Z_S j.1 E ≤ x' j}
      have hZ_S_meas : ∀ j, Measurable (Z_S j) := fun j ↦ by
        dsimp [Z_S]
        have hball_meas : ∀ T : Finset (DiscreteTorus d m),
            MeasurableSet {E : TorusEdge d m → ℝ |
              subsetFppBall p α E S v (subsetDiscoveryTime p α E S v j) = T} :=
          fun T ↦ measurableSet_subsetFppBall_eq p α S T v j
        have hrate_meas : Measurable (fun E : TorusEdge d m → ℝ ↦
            cutRate p α (subsetFppBall p α E S v (subsetDiscoveryTime p α E S v j)) U) := by
          have hrate_eq : (fun E : TorusEdge d m → ℝ ↦
              cutRate p α (subsetFppBall p α E S v (subsetDiscoveryTime p α E S v j)) U) =
              fun E ↦ ∑ T ∈ S.powerset,
                if subsetFppBall p α E S v (subsetDiscoveryTime p α E S v j) = T then
                  cutRate p α T U else 0 := by
            ext E
            have hmem : subsetFppBall p α E S v (subsetDiscoveryTime p α E S v j) ∈ S.powerset :=
              Finset.mem_powerset.mpr fun _ hu ↦ (mem_subsetFppBall.mp hu).1
            rw [Finset.sum_eq_single (subsetFppBall p α E S v (subsetDiscoveryTime p α E S v j))
              (fun T _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd hmem hnot)]
            simp
          rw [hrate_eq]
          exact Finset.measurable_sum _ fun T _ ↦ Measurable.ite (hball_meas T) measurable_const
            measurable_const
        exact hrate_meas.mul ((continuous_subsetDiscoveryTime p α S v (j + 1)).measurable.sub
          (continuous_subsetDiscoveryTime p α S v j).measurable)
      have hA_S_meas : MeasurableSet A_S := by
        have heq : A_S = ⋂ j : Fin k, {E | Z_S j.1 E ≤ x' j} := by ext E; simp [A_S]
        rw [heq]
        exact MeasurableSet.iInter fun j ↦ measurableSet_le (hZ_S_meas j.1) measurable_const
      have hA_S_inv : ∀ E₁ E₂ : TorusEdge d m → ℝ,
          (∀ e : TorusEdge d m, (∀ u ∈ e.1, u ∈ S) → E₁ e = E₂ e) → (E₁ ∈ A_S ↔ E₂ ∈ A_S) := by
        intro E₁ E₂ hE
        have hball_eq : ∀ (j : ℕ) (t : ℝ),
            subsetFppBall p α E₁ S v t = subsetFppBall p α E₂ S v t := fun _ t ↦ by
          ext u
          simp only [mem_subsetFppBall, subsetTransmissionTime_congr_edges p α hE v u]
        have htau_eq : ∀ j : ℕ,
            subsetDiscoveryTime p α E₁ S v j = subsetDiscoveryTime p α E₂ S v j :=
          fun j ↦ subsetDiscoveryTime_congr_edges p α hE v j
        have hZ_eq : ∀ j : ℕ, Z_S j E₁ = Z_S j E₂ := fun j ↦ by
          dsimp [Z_S]
          rw [htau_eq j, htau_eq (j + 1), hball_eq j]
        simp only [A_S, Set.mem_ofPred_eq]
        exact forall_congr' fun j ↦ by rw [hZ_eq j.1]
      have hae_A_eq : ∀ᵐ E ∂edgeSpaceMeasure d m,
          subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S → (E ∈ A ↔ E ∈ A_S) := by
        filter_upwards
          [ae_edgeSpaceMeasure_pos, ae_injOn_subsetTransmissionTime_edgeSpace hp α] with
          E hE_pos hE_inj hball
        have hE_nn : ∀ e, 0 ≤ E e := fun e ↦ (hE_pos e).le
        have hτ_k : subsetDiscoveryTime p α E U v k =
            S.sup' ⟨v, hvS⟩ (subsetTransmissionTime p α E S v) := by
          rw [hSk_sub]
          exact subsetDiscoveryTime_eq_sup'_of_subsetFppBall_eq hE_nn hSU hvS
            (hSk_sub ▸ hball)
        have hout : ∀ y ∈ U \ S,
            subsetDiscoveryTime p α E U v k < subsetTransmissionTime p α E U v y := by
          intro y hy
          have hy_not : y ∉ subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) := by
            rw [hball]; exact (Finset.mem_sdiff.mp hy).2
          exact not_le.mp fun hle ↦
            hy_not (mem_subsetFppBall.mpr ⟨(Finset.mem_sdiff.mp hy).1, hle⟩)
        have hball_eq_t : ∀ {t : ℝ}, t ≤ subsetDiscoveryTime p α E U v k →
            subsetFppBall p α E U v t = subsetFppBall p α E S v t := by
          intro t ht
          ext u
          rw [mem_subsetFppBall, mem_subsetFppBall]
          constructor
          · rintro ⟨huU, hle⟩
            have huS : u ∈ S := by
              by_contra hu_not
              exact (hout u (Finset.mem_sdiff.mpr ⟨huU, hu_not⟩)).not_ge (hle.trans ht)
            refine ⟨huS, ?_⟩
            rw [← subsetTransmissionTime_eq_of_subsetFppBall_eq hE_nn hSU hvS
              (hSk_sub ▸ hball) huS]
            exact hle
          · rintro ⟨huS, hle⟩
            refine ⟨hSU huS, ?_⟩
            rw [subsetTransmissionTime_eq_of_subsetFppBall_eq hE_nn hSU hvS
              (hSk_sub ▸ hball) huS]
            exact hle
        have htau_eq_j : ∀ {j : ℕ}, j ≤ k →
            subsetDiscoveryTime p α E U v j = subsetDiscoveryTime p α E S v j := by
          intro j hj
          have hj_lt_S : j < S.card := by omega
          have hj_lt_U : j < U.card := by omega
          have hS_ge : subsetDiscoveryTime p α E S v j ≤ subsetDiscoveryTime p α E U v k := by
            have hle_tS : subsetDiscoveryTime p α E S v j ≤
                S.sup' ⟨v, hvS⟩ (subsetTransmissionTime p α E S v) := by
              have htS_nn : 0 ≤ S.sup' ⟨v, hvS⟩ (subsetTransmissionTime p α E S v) :=
                (subsetTransmissionTime_nonneg hE_nn S v v).trans
                  (Finset.le_sup' (subsetTransmissionTime p α E S v) hvS)
              refine (subsetDiscoveryTime_le_iff hE_nn v hj_lt_S htS_nn).mpr ?_
              have hfull : subsetFppBall p α E S v
                  (S.sup' ⟨v, hvS⟩ (subsetTransmissionTime p α E S v)) = S := by
                ext x; simp only [mem_subsetFppBall, and_iff_left_iff_imp]
                exact fun hx ↦ Finset.le_sup' (subsetTransmissionTime p α E S v) hx
              rw [hfull]
              omega
            linarith
          have hU_ge : subsetDiscoveryTime p α E U v j ≤ subsetDiscoveryTime p α E U v k := by
            have hk_nn := subsetDiscoveryTime_nonneg p α E U v k
            refine (subsetDiscoveryTime_le_iff hE_nn v hj_lt_U hk_nn).mpr ?_
            have hk_ge := card_subsetFppBall_eq_of_injOn hE_nn (hE_inj U v (hSU hvS)) hk_lt
            omega
          refine le_antisymm ?_ ?_
          · refine (subsetDiscoveryTime_le_iff hE_nn v hj_lt_U
              (subsetDiscoveryTime_nonneg p α E S v j)).mpr ?_
            rw [hball_eq_t hS_ge]
            have hcardS := card_subsetFppBall_eq_of_injOn hE_nn (hE_inj S v hvS) hj_lt_S
            omega
          · refine (subsetDiscoveryTime_le_iff hE_nn v hj_lt_S
              (subsetDiscoveryTime_nonneg p α E U v j)).mpr ?_
            rw [← hball_eq_t hU_ge]
            have hcardU := card_subsetFppBall_eq_of_injOn hE_nn (hE_inj U v (hSU hvS)) hj_lt_U
            omega
        have hZ_eq_j : ∀ j : Fin k, Z j.1 E = Z_S j.1 E := fun j ↦ by
          dsimp [Z, Z_S, subsetExplorationIncrement]
          have hj1 : j.1 ≤ k := j.2.le
          have hj2 : j.1 + 1 ≤ k := j.2
          have hU_le : subsetDiscoveryTime p α E U v j.1 ≤ subsetDiscoveryTime p α E U v k := by
            have hk_nn := subsetDiscoveryTime_nonneg p α E U v k
            refine (subsetDiscoveryTime_le_iff hE_nn v (by omega) hk_nn).mpr ?_
            have hk_ge := card_subsetFppBall_eq_of_injOn hE_nn (hE_inj U v (hSU hvS)) hk_lt
            omega
          rw [htau_eq_j hj1, htau_eq_j hj2, ← htau_eq_j hj1, hball_eq_t hU_le]
        simp only [A, A_S, Set.mem_ofPred_eq]
        exact forall_congr' fun j ↦ by rw [hZ_eq_j j]
      have heq1 : (edgeSpaceMeasure d m).real {E | E ∈ A ∧
            subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S ∧
            x last < cutRate p α S U *
              (subsetDiscoveryTime p α E U v (k + 1) - subsetDiscoveryTime p α E U v k)} =
          (edgeSpaceMeasure d m).real {E | E ∈ A_S ∧
            subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S ∧
            x last < cutRate p α S U *
              (subsetDiscoveryTime p α E U v (k + 1) - subsetDiscoveryTime p α E U v k)} :=
        measureReal_congr (hae_A_eq.mono fun E hE ↦ by
          simp only [Set.mem_ofPred_eq]
          constructor <;> rintro ⟨h1, h2, h3⟩
          · exact ⟨(hE h2).mp h1, h2, h3⟩
          · exact ⟨(hE h2).mpr h1, h2, h3⟩)
      have heq2 : (edgeSpaceMeasure d m).real {E | E ∈ A ∧
            subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S} =
          (edgeSpaceMeasure d m).real {E | E ∈ A_S ∧
            subsetFppBall p α E U v (subsetDiscoveryTime p α E U v k) = S} :=
        measureReal_congr (hae_A_eq.mono fun E hE ↦ by
          simp only [Set.mem_ofPred_eq]
          constructor <;> rintro ⟨h1, h2⟩
          · exact ⟨(hE h2).mp h1, h2⟩
          · exact ⟨(hE h2).mpr h1, h2⟩)
      rw [heq1, heq2]
      have hstep := subset_increment_indep_and_exp_on_ball hp α hSU hvS (by omega) hA_S_meas
        hA_S_inv (t := x last)
      simpa [← hSk_sub, ← hk1] using hstep
    rw [hgt_prod, hA_prod]
    have hIoi : (expMeasure 1).real (Set.Ioi (x last)) = 1 - cdf (expMeasure 1) (x last) := by
      rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]
    have halg : (∏ j : Fin k, cdf (expMeasure 1) (x' j)) -
        (∏ j : Fin k, cdf (expMeasure 1) (x' j)) * (1 - cdf (expMeasure 1) (x last)) =
        (∏ j : Fin k, cdf (expMeasure 1) (x' j)) * cdf (expMeasure 1) (x last) := by ring
    rw [hIoi, halg]
    exact (Fin.prod_univ_castSucc (fun j : Fin (k + 1) ↦ cdf (expMeasure 1) (x j))).symm

/-- Joint unit-rate exponential law of the rescaled exploration increments inside a vertex subset
`U` containing `v`. -/
theorem hasLaw_subsetExplorationIncrement_pi {d m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : TorusEdge d m → Ω → ℝ}
    (hE : IsIidRateOneExp P E) {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ)
    {U : Finset (DiscreteTorus d m)} {v : DiscreteTorus d m} (hv : v ∈ U)
    {k : ℕ} (hk : k < U.card) :
    HasLaw (fun ω (j : Fin k) ↦ subsetExplorationIncrement p α (fun e ↦ E e ω) U v j.1)
      (Measure.pi fun _ : Fin k ↦ expMeasure 1) P := by
  have hlaw_edge := hE.hasLaw_edgeSpaceMeasure
  have hmeas_inc : Measurable (fun E₀ : TorusEdge d m → ℝ ↦
      fun j : Fin k ↦ subsetExplorationIncrement p α E₀ U v j.1) :=
    measurable_pi_iff.mpr fun j ↦ measurable_subsetExplorationIncrement p α U v j.1
  have hcomp : HasLaw (fun ω (j : Fin k) ↦ subsetExplorationIncrement p α (fun e ↦ E e ω) U v j.1)
      ((edgeSpaceMeasure d m).map fun E₀ (j : Fin k) ↦
        subsetExplorationIncrement p α E₀ U v j.1) P :=
    (hasLaw_map hmeas_inc.aemeasurable).comp hlaw_edge
  suffices heq : Measure.pi (fun _ : Fin k ↦ expMeasure 1) =
      ((edgeSpaceMeasure d m).map fun E₀ (j : Fin k) ↦
        subsetExplorationIncrement p α E₀ U v j.1) by
    rwa [← heq] at hcomp
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ν := (edgeSpaceMeasure d m).map fun E₀ (j : Fin k) ↦
    subsetExplorationIncrement p α E₀ U v j.1
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas_inc.aemeasurable).mpr inferInstance
  let C0 : Set (Set ℝ) := Set.range Set.Iic ∪ {Set.univ}
  have hC0_gen : MeasurableSpace.generateFrom C0 = (inferInstance : MeasurableSpace ℝ) := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
    · rintro s (⟨a, rfl⟩ | rfl) <;> simp [measurableSet_Iic]
    · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic ℝ]
      exact MeasurableSpace.generateFrom_mono Set.subset_union_left
  have hC0_pi : IsPiSystem C0 := by
    rintro s₁ (⟨a, rfl⟩ | rfl) s₂ (⟨b, rfl⟩ | rfl) _
    · exact Or.inl ⟨min a b, Set.Iic_inter_Iic.symm⟩
    · exact Or.inl ⟨a, by simp⟩
    · exact Or.inl ⟨b, by simp⟩
    · exact Or.inr (by simp)
  have hC0_span : (expMeasure 1).FiniteSpanningSetsIn C0 :=
    { set := fun _ ↦ Set.univ
      set_mem := fun _ ↦ Or.inr rfl
      finite := fun _ ↦ measure_lt_top _ _
      spanning := iUnion_const Set.univ }
  refine Measure.pi_eq_generateFrom (fun _ ↦ hC0_gen) (fun _ ↦ hC0_pi)
    (fun _ ↦ hC0_span) ?_
  intro s hs
  have h_all : ∀ j : Fin k, (∃ u : ℝ, s j = Set.Iic u) ∨ s j = Set.univ := fun j ↦ by
    rcases hs j with ⟨u, hu⟩ | hu
    · exact Or.inl ⟨u, hu.symm⟩
    · exact Or.inr (Set.mem_singleton_iff.mp hu)
  classical
  let T : Finset (Fin k) := Finset.univ.filter fun j ↦ s j ≠ Set.univ
  let u : Fin k → ℝ := fun j ↦ if h : ∃ a : ℝ, s j = Set.Iic a then Classical.choose h else 0
  have hs_eq : s = fun j ↦ if j ∈ T then Set.Iic (u j) else Set.univ := by
    ext j x
    rcases h_all j with ⟨a, ha⟩ | hu
    · by_cases ha_univ : Set.Iic a = Set.univ
      · exfalso; linarith [Set.mem_Iic.mp (ha_univ.symm ▸ Set.mem_univ (a + 1))]
      · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha ▸ ha_univ⟩
        have hex : ∃ b : ℝ, s j = Set.Iic b := ⟨a, ha⟩
        have hch : s j = Set.Iic (Classical.choose hex) := Classical.choose_spec hex
        simp [hjT, u, hex, ← hch]
    · simp [T, hu]
  rw [(Measure.pi_pi _ s).symm, hs_eq]
  have hIic_seq : ∀ x : Fin k → ℝ,
      ν (Set.univ.pi fun j ↦ Set.Iic (x j)) =
        (Measure.pi fun _ : Fin k ↦ expMeasure 1) (Set.univ.pi fun j ↦ Set.Iic (x j)) := by
    intro x
    have hmeas_box : MeasurableSet (Set.univ.pi fun j : Fin k ↦ Set.Iic (x j)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
    have h0 := subset_explorationIncrement_joint_cdf hp α hv k hk x
    have hpre_set_eq : (fun E₀ (j : Fin k) ↦ subsetExplorationIncrement p α E₀ U v j.1) ⁻¹'
          (Set.univ.pi fun j ↦ Set.Iic (x j)) =
        {E | ∀ j : Fin k, subsetExplorationIncrement p α E U v j.1 ≤ x j} := by
      ext E
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic, Set.mem_ofPred_eq]
    have h0' : (edgeSpaceMeasure d m).real ((fun E₀ (j : Fin k) ↦
        subsetExplorationIncrement p α E₀ U v j.1) ⁻¹' (Set.univ.pi fun j ↦ Set.Iic (x j))) =
        ∏ j : Fin k, cdf (expMeasure 1) (x j) := by rw [hpre_set_eq]; exact h0
    have hreal_lhs : ν.real (Set.univ.pi fun j ↦ Set.Iic (x j)) =
        (Measure.pi fun _ : Fin k ↦ expMeasure 1).real (Set.univ.pi fun j ↦ Set.Iic (x j)) := by
      have hν_real : ν.real (Set.univ.pi fun j ↦ Set.Iic (x j)) =
          (edgeSpaceMeasure d m).real ((fun E₀ (j : Fin k) ↦
            subsetExplorationIncrement p α E₀ U v j.1) ⁻¹' (Set.univ.pi fun j ↦ Set.Iic (x j))) :=
        map_measureReal_apply hmeas_inc hmeas_box
      rw [hν_real, h0', measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← measureReal_def, ← cdf_eq_real]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_lhs
  let x_n : ℕ → Fin k → ℝ := fun n j ↦ if j ∈ T then u j else (n : ℝ)
  have hmono : Monotone fun n ↦ Set.univ.pi fun j ↦ Set.Iic (x_n n j) := by
    intro a b hab w hw j _
    have hj : w j ≤ x_n a j := Set.mem_Iic.mp (hw j trivial)
    dsimp [x_n] at hj ⊢
    by_cases hjT : j ∈ T
    · simp only [hjT, ↓reduceIte, Set.mem_Iic] at hj ⊢; exact hj
    · simp only [hjT, ↓reduceIte, Set.mem_Iic] at hj ⊢
      exact hj.trans (Nat.cast_le.mpr hab)
  have hunion : (⋃ n : ℕ, Set.univ.pi fun j ↦ Set.Iic (x_n n j)) =
      Set.univ.pi fun j ↦ if j ∈ T then Set.Iic (u j) else Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_univ_pi]
    constructor
    · rintro ⟨n, hn⟩ j
      have hj := hn j
      by_cases hjT : j ∈ T
      · simp only [hjT, ↓reduceIte, x_n] at hj ⊢; exact hj
      · simp only [hjT, ↓reduceIte]; exact Set.mem_univ _
    · intro hw
      by_cases hk0 : 0 < k
      · obtain ⟨N, hN⟩ := exists_nat_gt ((Finset.univ : Finset (Fin k)).sup'
          ⟨⟨0, hk0⟩, Finset.mem_univ _⟩ fun j ↦ max (w j) 0)
        refine ⟨N, fun j ↦ ?_⟩
        have hj := hw j
        by_cases hjT : j ∈ T
        · simp only [hjT, ↓reduceIte, x_n] at hj ⊢; exact hj
        · simp only [hjT, ↓reduceIte, Set.mem_Iic, x_n]
          exact (le_max_left (w j) 0).trans ((Finset.le_sup'
            (fun i ↦ max (w i) 0) (Finset.mem_univ j)).trans hN.le)
      · have hk_zero : k = 0 := by omega
        subst hk_zero
        exact ⟨0, fun j ↦ j.elim0⟩
  have hlim1 : Tendsto (fun n ↦ ν (Set.univ.pi fun j ↦ Set.Iic (x_n n j)))
      atTop (𝓝 (ν (Set.univ.pi fun j ↦ if j ∈ T then Set.Iic (u j) else Set.univ))) := by
    rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
  have hlim2 : Tendsto (fun n ↦ (Measure.pi fun _ : Fin k ↦ expMeasure 1)
      (Set.univ.pi fun j ↦ Set.Iic (x_n n j)))
      atTop (𝓝 ((Measure.pi fun _ : Fin k ↦ expMeasure 1)
        (Set.univ.pi fun j ↦ if j ∈ T then Set.Iic (u j) else Set.univ))) := by
    rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
  exact tendsto_nhds_unique (hlim1.congr fun n ↦ hIic_seq (x_n n)) hlim2

/-- Rescaled `j`-th exploration increment `Λ(B_v(τ_{j-1})) * (τ_j - τ_{j-1})` (`j = 1, ..., k`). -/
noncomputable def explorationIncrement {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v : DiscreteTorus d m) (j : ℕ) : ℝ :=
  explorationRate p α (fppBall p α E v (discoveryTime p α E v j)) *
    (discoveryTime p α E v (j + 1) - discoveryTime p α E v j)

theorem explorationIncrement_def {d m : ℕ} (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v : DiscreteTorus d m) (j : ℕ) :
    explorationIncrement p α E v j =
      explorationRate p α (fppBall p α E v (discoveryTime p α E v j)) *
        (discoveryTime p α E v (j + 1) - discoveryTime p α E v j) := by rfl

@[simp] theorem subsetExplorationIncrement_univ {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (E : TorusEdge d m → ℝ) (v : DiscreteTorus d m) (j : ℕ) :
    subsetExplorationIncrement p α E Finset.univ v j = explorationIncrement p α E v j := by
  simp only [subsetExplorationIncrement_def, explorationIncrement_def, subsetFppBall_univ,
    subsetDiscoveryTime_univ, cutRate_univ]

theorem measurable_explorationIncrement {d m : ℕ} [NeZero m] (p : ℝ≥0∞) (α : ℝ)
    (v : DiscreteTorus d m) (j : ℕ) :
    Measurable (fun E : TorusEdge d m → ℝ ↦ explorationIncrement p α E v j) := by
  simpa only [subsetExplorationIncrement_univ] using
    measurable_subsetExplorationIncrement p α Finset.univ v j

/-- Joint distribution of the rescaled exploration increments: for any `k < m ^ d` and any vertex
`v`, the `k` rescaled inter-discovery increments `explorationIncrement p α (fun e ↦ E e ω) v j` are
i.i.d. unit-rate exponentials. -/
theorem hasLaw_explorationIncrement_pi {d m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : TorusEdge d m → Ω → ℝ}
    (hE : IsIidRateOneExp P E) {p : ℝ≥0∞} (hp : 1 ≤ p) (α : ℝ) (v : DiscreteTorus d m)
    {k : ℕ} (hk : k < m ^ d) :
    HasLaw (fun ω (j : Fin k) ↦ explorationIncrement p α (fun e ↦ E e ω) v j.1)
      (Measure.pi fun _ : Fin k ↦ expMeasure 1) P := by
  have hk_card : k < (Finset.univ : Finset (DiscreteTorus d m)).card := by
    simpa [card_discreteTorus] using hk
  simpa only [subsetExplorationIncrement_univ] using
    hasLaw_subsetExplorationIncrement_pi hE hp α (Finset.mem_univ v) hk_card

end Papers.arxiv_2311_16088
