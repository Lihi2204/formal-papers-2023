module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Virgo, "Unifilar Machines and the
   Adjoint Structure of Bayesian Filtering", arXiv:2305.02826 (v2),
   https://arxiv.org/abs/2305.02826, DOI: https://doi.org/10.4204/EPTCS.397.18. Original paper
   copyright (c) 2023 Nathaniel Virgo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2305_02826.DeFinettiTrajectory

/-!
# Repaired Jacobs–Staton de Finetti Terminality in `Stoch` and `BorelStoch`

Proves the repaired Jacobs–Staton de Finetti terminal-object theorems on exchangeable Boolean
generators in `Stoch.{0}` (`isTerminal_sampGeneratorExchStochBool`) and `BorelStoch.{0}`
(`isTerminal_sampGeneratorExchBorelBool`), together with a non-degenerate 2-state Bernoulli mixture
positive witness (`twoCoinMixtureExchBorel`, `nonempty_unique_hom_twoCoinMixtureExchBorel`).

## Main declarations

* `isTerminal_sampGeneratorExchStochBool`: terminality of `sampGeneratorExchStochBool` in
  `ExchangeableGenerator Stoch.{0} boolStoch`.
* `isTerminal_sampGeneratorExchBorelBool`: terminality of `sampGeneratorExchBorelBool` in
  `ExchangeableGenerator BorelStoch.{0} (BorelStoch.of Bool)`.
* `twoCoinMixtureExchBorel`, `nonempty_unique_hom_twoCoinMixtureExchBorel`: non-degenerate
  positive witness of exchangeable generator terminality in `BorelStoch.{0}`.
-/

public section

universe v u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

section Terminality

private lemma infinitePi_map_prefixProj (q : ProbabilityMeasure Bool) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)).map
        (TauCeti.Probability.prefixProj Bool n) =
      Measure.pi (fun _ : Fin n ↦ (q : Measure Bool)) := by
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  rw [Measure.map_apply (TauCeti.Probability.measurable_prefixProj n) (MeasurableSet.univ_pi hS)]
  have hpre : (TauCeti.Probability.prefixProj Bool n ⁻¹' Set.univ.pi S) =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Set.univ) := by
    ext η
    simp only [Set.mem_preimage, TauCeti.Probability.prefixProj_apply,
      Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h k hk ↦ by rw [dite_eq_left hk]; exact h ⟨k, hk⟩ (Set.mem_univ _),
      fun h i _ ↦ by have := h i.1 i.isLt; rwa [dite_eq_left i.isLt] at this⟩
  rw [hpre, Measure.infinitePi_pi _ (fun k hk ↦ by
    have hk' : k < n := Finset.mem_range.mp hk
    rw [dite_eq_left hk']; exact hS _)]
  exact Finset.prod_bij (fun k hk ↦ (⟨k, Finset.mem_range.mp hk⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩)
    (fun k hk ↦ by rw [dite_eq_left (Finset.mem_range.mp hk)])

private lemma infinitePi_map_split (q : ProbabilityMeasure Bool) :
    (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)).map
        (fun η : ℕ → Bool ↦ (η 0, fun k : ℕ ↦ η (k + 1))) =
      (q : Measure Bool).prod (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)) := by
  let e : Bool × (ℕ → Bool) ≃ᵐ (ℕ → Bool) :=
    { toFun := fun p k ↦ Nat.casesOn k p.1 p.2
      invFun := fun η ↦ (η 0, fun k ↦ η (k + 1))
      left_inv := fun ⟨b, η⟩ ↦ Prod.ext rfl (funext fun k ↦ by cases k <;> rfl)
      right_inv := fun η ↦ funext fun k ↦ by cases k <;> rfl
      measurable_toFun := measurable_pi_iff.mpr fun k ↦ by
        cases k with
        | zero => exact measurable_fst
        | succ k => exact (measurable_pi_apply k).comp measurable_snd
      measurable_invFun :=
        (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)) }
  have hmap : ((q : Measure Bool).prod (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool))).map e =
      Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool) := by
    refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
    cases n with
    | zero =>
        ext T _
        rcases Set.eq_empty_or_nonempty T with rfl | ⟨w, hw⟩
        · simp
        · have hTu : T = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
            rwa [Subsingleton.elim x Fin.elim0, ← Subsingleton.elim w Fin.elim0]
          subst hTu; simp
    | succ n =>
        rw [infinitePi_map_prefixProj q (n + 1),
          Measure.map_map (TauCeti.Probability.measurable_prefixProj (n + 1)) e.measurable]
        refine (Measure.pi_eq fun S hS ↦ ?_).symm
        rw [Measure.map_apply
          ((TauCeti.Probability.measurable_prefixProj (n + 1)).comp e.measurable)
          (MeasurableSet.univ_pi hS)]
        have hpre : (TauCeti.Probability.prefixProj Bool (n + 1) ∘ e) ⁻¹' Set.univ.pi S =
            S 0 ×ˢ (TauCeti.Probability.prefixProj Bool n ⁻¹'
              Set.univ.pi (fun i : Fin n ↦ S i.succ)) := by
          ext ⟨b, η⟩
          simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ_pi, Set.mem_prod,
            TauCeti.Probability.prefixProj_apply]
          exact ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i⟩
        rw [hpre, Measure.prod_prod, Fin.prod_univ_succ]
        congr 1
        have hpi := congrArg (fun m : Measure (Fin n → Bool) ↦
            m (Set.univ.pi fun i : Fin n ↦ S i.succ)) (infinitePi_map_prefixProj q n)
        rw [Measure.map_apply (TauCeti.Probability.measurable_prefixProj n)
          (MeasurableSet.univ_pi fun i : Fin n ↦ hS i.succ)] at hpi
        rw [hpi, Measure.pi_pi]
  calc
    (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)).map (⇑e.symm)
      = (((q : Measure Bool).prod (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool))).map e).map
          (⇑e.symm) := by rw [hmap]
    _ = ((q : Measure Bool).prod (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool))).map
          (e.symm ∘ e) := Measure.map_map e.symm.measurable e.measurable
    _ = (q : Measure Bool).prod (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)) := by simp

private lemma generatorStep_sampGeneratorStochBool_hom (q : ProbabilityMeasure Bool) :
    (generatorStep sampGeneratorStochBool).hom.hom q =
      (q : Measure Bool).prod (Measure.dirac q) := by
  rw [generatorStep_statModelComb sampStochBool, stoch_comp_hom_hom, stoch_comul_hom_hom,
    stoch_tensorHom_hom_hom, stochOfKernel_hom_hom]
  have hid : (𝟙 (stochOf (ProbabilityMeasure Bool)) :
      stochOf (ProbabilityMeasure Bool) ⟶ stochOf (ProbabilityMeasure Bool)).hom.hom =
      Kernel.id := rfl
  rw [hid, Kernel.comp_apply, Kernel.copy_apply, Measure.dirac_bind (Kernel.measurable _),
    Kernel.parallelComp_apply, Kernel.id_apply, TauCeti.Probability.samplingKernel_apply]

private lemma generatorStep_comm_iff {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {O : C} {M N : Generator C O} (f : M.state ⟶ N.state) :
    M.step ≫ (𝟙 O ⊗ₘ f) = (𝟙 (𝟙_ C) ⊗ₘ f) ≫ N.step ↔
      generatorStep M ≫ (𝟙 O ⊗ₘ f) = f ≫ generatorStep N := by
  constructor
  · intro h
    rw [generatorStep_def, generatorStep_def, Category.assoc, h]
    slice_lhs 1 2 => rw [id_tensorHom, ← leftUnitor_inv_naturality]
    rw [Category.assoc]
  · intro h
    have h1 := congr_arg (fun m ↦ (λ_ M.state).hom ≫ m) h
    simp only [generatorStep_def, Category.assoc] at h1
    rw [Iso.hom_inv_id_assoc, ← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
      ← id_tensorHom] at h1
    exact h1

private noncomputable def toSampExchStochHom
    (M : ExchangeableGenerator Stoch.{0} boolStoch) :
    M ⟶ sampGeneratorExchStochBool :=
  let κ := (generatorStep M.toGenerator).hom.hom
  have : IsMarkovKernel κ := (generatorStep M.toGenerator).property
  have : IsMarkovKernel ((pathKernel κ).map empFreqBool) :=
    Kernel.IsMarkovKernel.map _ measurable_empFreqBool
  { hom := stochOfKernel (X := M.state) (Y := stochOf (ProbabilityMeasure Bool))
      ((pathKernel κ).map empFreqBool)
    comm := by
      rw [generatorStep_comm_iff (M := M.toGenerator)
        (N := sampGeneratorExchStochBool.toGenerator)]
      ext s T hT
      let ρ : ProbabilityMeasure (ℕ → Bool) := ⟨pathKernel κ s, inferInstance⟩
      let π := TauCeti.Probability.deFinettiEquiv.symm
        ⟨ρ, exchangeableLaw_pathKernel M.exchangeable s⟩
      have hbar : (pathKernel κ s) =
          ((pathKernel κ).map empFreqBool s).bind
            (fun q : ProbabilityMeasure Bool ↦
              Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)) := by
        have h1 : pathKernel κ s =
            Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure Bool)) :=
          (TauCeti.Probability.deFinettiBarycenter_deFinettiEquiv_symm
            ⟨ρ, exchangeableLaw_pathKernel M.exchangeable s⟩).symm
        have h2 := map_empFreqBool_deFinettiBarycenter π
        rw [← h1, ← Kernel.map_apply _ measurable_empFreqBool] at h2
        rw [Measure.deFinettiBarycenter_def, ← h2] at h1
        exact h1
      have hL : ((stochOfKernel ((pathKernel κ).map empFreqBool) ≫
          generatorStep sampGeneratorExchStochBool.toGenerator).hom.hom s) T =
          ((pathKernel κ s).map fun η : ℕ → Bool ↦ (η 0, empFreqBool η)) T := by
        rw [stoch_comp_hom_hom, stochOfKernel_hom_hom, Kernel.comp_apply]
        have hstepS : ⇑(generatorStep sampGeneratorExchStochBool.toGenerator).hom.hom =
            fun q : ProbabilityMeasure Bool ↦ (q : Measure Bool).prod (Measure.dirac q) :=
          funext fun q ↦ generatorStep_sampGeneratorStochBool_hom q
        rw [hstepS]
        have hmeas : Measurable (fun η : ℕ → Bool ↦ (η 0, empFreqBool η)) :=
          (measurable_pi_apply 0).prodMk measurable_empFreqBool
        rw [hbar, Measure.map_bind TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable
          hmeas.aemeasurable]
        refine congrArg (fun m : Measure (Bool × ProbabilityMeasure Bool) ↦ m T)
          (Measure.bind_congr_right (.of_forall fun (q : ProbabilityMeasure Bool) ↦ ?_))
        dsimp only
        have hae : (fun η : ℕ → Bool ↦ (η 0, empFreqBool η)) =ᵐ[
            Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)] fun η ↦ (η 0, q) := by
          filter_upwards [empFreqBool_ae_eq_infinitePi q] with η hη; simp [hη]
        have hm_mk : Measurable (fun b : Bool ↦ (b, q)) := measurable_prodMk_right
        have hm_ev : Measurable (fun η : ℕ → Bool ↦ η 0) := measurable_pi_apply 0
        rw [Measure.map_congr hae,
          show (fun η : ℕ → Bool ↦ (η 0, q)) =
            (fun b : Bool ↦ (b, q)) ∘ (fun η ↦ η 0) from rfl,
          ← Measure.map_map hm_mk hm_ev, Measure.infinitePi_map_eval _ 0, ← Measure.prod_dirac q]
      have hR : ((generatorStep M.toGenerator ≫
          (𝟙 boolStoch ⊗ₘ stochOfKernel ((pathKernel κ).map empFreqBool))).hom.hom s) T =
          ((pathKernel κ s).map fun η : ℕ → Bool ↦ (η 0, empFreqBool η)) T := by
        rw [stoch_comp_hom_hom, stoch_tensorHom_hom_hom, stochOfKernel_hom_hom]
        have hid : (𝟙 boolStoch : boolStoch ⟶ boolStoch).hom.hom = Kernel.id := rfl
        rw [hid, Kernel.comp_apply]
        have hsplit : (fun η : ℕ → Bool ↦ (η 0, empFreqBool η)) =
            (fun q : Bool × (ℕ → Bool) ↦ (q.1, empFreqBool q.2)) ∘
              (fun η : ℕ → Bool ↦ (η 0, fun k : ℕ ↦ η (k + 1))) := by
          ext η <;> simp [empFreqBool_shift]
        have hmeas1 : Measurable (fun q : Bool × (ℕ → Bool) ↦ (q.1, empFreqBool q.2)) :=
          measurable_fst.prodMk (measurable_empFreqBool.comp measurable_snd)
        have hmeas2 : Measurable (fun η : ℕ → Bool ↦ (η 0, fun k : ℕ ↦ η (k + 1))) :=
          (measurable_pi_apply 0).prodMk
            (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
        have hkern_meas : Measurable fun p : Bool × M.state.obj ↦
            (pathKernel κ p.2).map fun η' : ℕ → Bool ↦ (p.1, η') := by
          have hite :
              (fun p : Bool × M.state.obj ↦
                (pathKernel κ p.2).map fun η' : ℕ → Bool ↦ (p.1, η')) =
                fun p : Bool × M.state.obj ↦
                  if p.1 then (pathKernel κ p.2).map fun η' ↦ (true, η')
                  else (pathKernel κ p.2).map fun η' ↦ (false, η') := by
            ext p; cases p.1 <;> simp
          rw [hite]
          exact Measurable.ite (measurable_fst (measurableSet_singleton true))
            ((Measure.measurable_map _ (measurable_const.prodMk measurable_id)).comp
              ((pathKernel κ).measurable.comp measurable_snd))
            ((Measure.measurable_map _ (measurable_const.prodMk measurable_id)).comp
              ((pathKernel κ).measurable.comp measurable_snd))
        rw [hsplit, ← Measure.map_map hmeas1 hmeas2, pathKernel_oneStep κ s,
          Measure.map_bind hkern_meas.aemeasurable hmeas1.aemeasurable]
        congr 2 with p
        rw [Kernel.parallelComp_apply, Kernel.id_apply, Kernel.map_apply _ measurable_empFreqBool,
          Measure.dirac_prod, Measure.map_map measurable_prodMk_left measurable_empFreqBool,
          Measure.map_map hmeas1 measurable_prodMk_left]
        rfl
      exact hR.trans hL.symm }

/-- **Repaired Jacobs–Staton de Finetti terminality (`Stoch`)**: the nonparametric Boolean
sampling generator `sampGeneratorExchStochBool` is terminal in the category
`ExchangeableGenerator Stoch.{0} boolStoch`. -/
noncomputable def isTerminal_sampGeneratorExchStochBool :
    Limits.IsTerminal sampGeneratorExchStochBool :=
  Limits.IsTerminal.ofUniqueHom toSampExchStochHom fun M g ↦ by
    refine ExchangeableGenerator.hom_ext ?_
    ext1; ext1; ext s T _
    let κ := (generatorStep M.toGenerator).hom.hom
    have : IsMarkovKernel κ := (generatorStep M.toGenerator).property
    let σ : M.state.obj → Measure (ProbabilityMeasure Bool) := fun s' ↦ g.hom.hom.hom s'
    have hprob : ∀ s', IsProbabilityMeasure (σ s') :=
      fun s' ↦ g.hom.property.isProbabilityMeasure s'
    let μ : M.state.obj → Measure (ℕ → Bool) := fun s' ↦ Measure.deFinettiBarycenter (σ s')
    have hcomm : ∀ s', (σ s').bind (fun q : ProbabilityMeasure Bool ↦
        (q : Measure Bool).prod (Measure.dirac q)) =
        (κ s').bind (fun p : Bool × M.state.obj ↦ (Measure.dirac p.1).prod (σ p.2)) := by
      intro s'
      have hg := congrArg (fun (m : M.state ⟶ boolStoch ⊗ sampGeneratorExchStochBool.state) ↦
          m.hom.hom s') ((generatorStep_comm_iff g.hom).mp g.comm).symm
      rw [stoch_comp_hom_hom, stoch_comp_hom_hom, stoch_tensorHom_hom_hom, Kernel.comp_apply,
        Kernel.comp_apply] at hg
      have hid : (𝟙 boolStoch : boolStoch ⟶ boolStoch).hom.hom = Kernel.id := rfl
      rw [hid] at hg
      have hstepS : ⇑(generatorStep sampGeneratorExchStochBool.toGenerator).hom.hom =
          fun q : ProbabilityMeasure Bool ↦ (q : Measure Bool).prod (Measure.dirac q) :=
        funext fun q ↦ generatorStep_sampGeneratorStochBool_hom q
      have hparS : ⇑(Kernel.id ∥ₖ g.hom.hom.hom) =
          fun p : Bool × M.state.obj ↦ (Measure.dirac p.1).prod (g.hom.hom.hom p.2) :=
        funext fun p ↦ by rw [Kernel.parallelComp_apply, Kernel.id_apply]
      rw [hstepS, hparS] at hg
      exact hg
    have hone : ∀ s', (μ s').map (fun η : ℕ → Bool ↦ (η 0, fun k : ℕ ↦ η (k + 1))) =
        (κ s').bind fun p : Bool × M.state.obj ↦ (μ p.2).map fun η' : ℕ → Bool ↦ (p.1, η') := by
      intro s'
      have hmeas : Measurable (fun η : ℕ → Bool ↦ (η 0, fun k : ℕ ↦ η (k + 1))) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
      have hpi_meas : Measurable
          (fun q : ProbabilityMeasure Bool ↦ Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)) :=
        TauCeti.MeasureTheory.measurable_infinitePi_const
      dsimp only [μ]
      rw [Measure.deFinettiBarycenter_def,
        Measure.map_bind hpi_meas.aemeasurable hmeas.aemeasurable]
      simp_rw [infinitePi_map_split]
      let η : Kernel (ProbabilityMeasure Bool) (ℕ → Bool) := Kernel.mk _ hpi_meas
      have : IsMarkovKernel η := ⟨fun q ↦ by
        change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool))
        infer_instance⟩
      let K : Kernel (Bool × ProbabilityMeasure Bool) (Bool × (ℕ → Bool)) :=
        (Kernel.id : Kernel Bool Bool) ∥ₖ η
      have hK : ∀ r, K r =
          (Measure.dirac r.1).prod (Measure.infinitePi fun _ : ℕ ↦ (r.2 : Measure Bool)) :=
        fun r ↦ by rw [Kernel.parallelComp_apply, Kernel.id_apply]; rfl
      have hL : (σ s').bind (fun q : ProbabilityMeasure Bool ↦
          (q : Measure Bool).prod (Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool))) =
          ((σ s').bind fun q : ProbabilityMeasure Bool ↦
            (q : Measure Bool).prod (Measure.dirac q)).bind K := by
        have hmeasL : Measurable (fun q : ProbabilityMeasure Bool ↦
            (q : Measure Bool).prod (Measure.dirac q)) := by
          rw [← funext generatorStep_sampGeneratorStochBool_hom]
          exact (generatorStep sampGeneratorStochBool).hom.hom.measurable
        rw [Measure.bind_bind hmeasL.aemeasurable K.measurable.aemeasurable]
        refine Measure.bind_congr_right (.of_forall fun q ↦ ?_)
        dsimp only
        rw [Measure.prod_dirac,
          Measure.bind_map measurable_prodMk_right.aemeasurable K.measurable.aemeasurable]
        ext U hU
        have hKa : Measurable (fun a : Bool ↦ K (a, q)) :=
          K.measurable.comp measurable_prodMk_right
        rw [Measure.bind_apply hU hKa.aemeasurable, Measure.prod_apply hU]
        refine lintegral_congr fun b ↦ ?_
        rw [hK, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hU]
      have hR : (κ s').bind (fun p : Bool × M.state.obj ↦
          (Measure.deFinettiBarycenter (σ p.2)).map fun η' : ℕ → Bool ↦ (p.1, η')) =
          ((κ s').bind fun p : Bool × M.state.obj ↦ (Measure.dirac p.1).prod (σ p.2)).bind K := by
        have hmeasR : Measurable (fun p : Bool × M.state.obj ↦
            (Measure.dirac p.1).prod (σ p.2)) := by
          have heq : (fun p : Bool × M.state.obj ↦ (Measure.dirac p.1).prod (σ p.2)) =
              ⇑(Kernel.id ∥ₖ g.hom.hom.hom) :=
            funext fun p ↦ by rw [Kernel.parallelComp_apply, Kernel.id_apply]
          rw [heq]
          exact (Kernel.id ∥ₖ g.hom.hom.hom).measurable
        rw [Measure.bind_bind hmeasR.aemeasurable K.measurable.aemeasurable]
        refine Measure.bind_congr_right (.of_forall fun p ↦ ?_)
        dsimp only
        rw [Measure.dirac_prod,
          Measure.bind_map measurable_prodMk_left.aemeasurable K.measurable.aemeasurable,
          Measure.deFinettiBarycenter_def,
          Measure.map_bind hpi_meas.aemeasurable measurable_prodMk_left.aemeasurable]
        refine Measure.bind_congr_right (.of_forall fun q ↦ ?_)
        dsimp only
        rw [hK, Measure.dirac_prod]
      rw [hL, hcomm s', ← hR]
    have hpref : ∀ (n : ℕ) (s' : M.state.obj),
        (μ s').map (TauCeti.Probability.prefixProj Bool n) =
          (pathKernel κ s').map (TauCeti.Probability.prefixProj Bool n) := by
      intro n
      induction n with
      | zero =>
          intro s'
          ext U _
          rcases Set.eq_empty_or_nonempty U with rfl | ⟨w, hw⟩
          · simp
          · have hTu : U = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
              rwa [Subsingleton.elim x Fin.elim0, ← Subsingleton.elim w Fin.elim0]
            subst hTu
            have := hprob s'
            have : IsProbabilityMeasure (μ s') :=
              Measure.isProbabilityMeasure_deFinettiBarycenter (σ s')
            simp
      | succ n ih =>
          intro s'
          have hμ_meas : Measurable μ := by
            have hpi : Measurable (fun q : ProbabilityMeasure Bool ↦
                Measure.infinitePi fun _ : ℕ ↦ (q : Measure Bool)) :=
              TauCeti.MeasureTheory.measurable_infinitePi_const
            let η : Kernel (ProbabilityMeasure Bool) (ℕ → Bool) := Kernel.mk _ hpi
            have hkern : μ = fun s'' ↦ (η ∘ₖ g.hom.hom.hom) s'' :=
              funext fun s'' ↦ by
                dsimp only [μ]
                rw [Kernel.comp_apply, Measure.deFinettiBarycenter_def]; rfl
            rw [hkern]
            exact (η ∘ₖ g.hom.hom.hom).measurable
          rw [map_prefixProj_succ_of_oneStep κ μ hμ_meas hone n s',
            map_prefixProj_succ_of_oneStep κ (pathKernel κ) (pathKernel κ).measurable
              (pathKernel_oneStep κ) n s']
          simp_rw [ih]
    have := hprob s
    have hμpath : μ s = pathKernel κ s :=
      TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ hpref n s
    have hmap := congrArg (fun m : Measure (ℕ → Bool) ↦ m.map empFreqBool) hμpath
    have hσ : σ s = (μ s).map empFreqBool :=
      (map_empFreqBool_deFinettiBarycenter ⟨σ s, hprob s⟩).symm
    rw [← hσ, ← Kernel.map_apply _ measurable_empFreqBool] at hmap
    simpa [toSampExchStochHom] using
      congrArg (fun m : Measure (ProbabilityMeasure Bool) ↦ m T) hmap

private noncomputable def borelGeneratorToStoch
    (M : Generator BorelStoch.{0} (BorelStoch.of Bool)) :
    Generator Stoch.{0} boolStoch where
  state := M.state.toStoch
  step := @stochOfKernel (𝟙_ Stoch.{0} ⊗ M.state.toStoch) (boolStoch ⊗ M.state.toStoch)
    M.step.hom M.step.isMarkov
  readout := @stochOfKernel M.state.toStoch boolStoch M.readout.hom M.readout.isMarkov
  marginalFst_step := by
    have : @IsMarkovKernel (𝟙_ Stoch.{0} ⊗ M.state.toStoch).obj.carrier
        (boolStoch ⊗ M.state.toStoch).obj.carrier
        (𝟙_ Stoch.{0} ⊗ M.state.toStoch).obj.str
        (boolStoch ⊗ M.state.toStoch).obj.str M.step.hom := M.step.isMarkov
    have : @IsMarkovKernel M.state.toStoch.obj.carrier boolStoch.obj.carrier
        M.state.toStoch.obj.str boolStoch.obj.str M.readout.hom := M.readout.isMarkov
    have hm0 := congrArg BorelStoch.Hom.hom M.marginalFst_step
    rw [BorelStoch.marginalFst_hom, BorelStoch.comp_hom, BorelStoch.tensorHom_hom,
      BorelStoch.leftUnitor_hom_hom, BorelStoch.counit_hom] at hm0
    have hdiscS : (ε[𝟙_ Stoch.{0}]).hom.hom = Kernel.discard PUnit := rfl
    ext x U _
    have hm := congrArg (fun κ ↦ κ x U) hm0
    rw [stoch_marginalFst_hom_hom, stoch_comp_hom_hom, stoch_tensorHom_hom_hom,
      stoch_leftUnitor_hom_hom, hdiscS]
    exact hm

private lemma isExchangeable_borelGeneratorToStoch
    {M : Generator BorelStoch.{0} (BorelStoch.of Bool)}
    (hM : IsExchangeableGenerator M) :
    IsExchangeableGenerator (borelGeneratorToStoch M) := by
  rw [isExchangeableGenerator_def]
  have hm0 := congrArg BorelStoch.Hom.hom hM
  have hstepB : (generatorStep M).hom =
      M.step.hom ∘ₖ Kernel.deterministic (fun x : M.state.obj ↦ (PUnit.unit, x))
        (measurable_const.prodMk measurable_id) := by
    rw [generatorStep_def, BorelStoch.comp_hom, BorelStoch.leftUnitor_inv_hom]
  rw [BorelStoch.comp_hom, BorelStoch.whiskerRight_hom, BorelStoch.braiding_hom_hom,
    generatorTwoStep_def, BorelStoch.comp_hom, BorelStoch.comp_hom, BorelStoch.associator_inv_hom,
    BorelStoch.tensorHom_hom, BorelStoch.id_hom, hstepB] at hm0
  have hstepS : (generatorStep (borelGeneratorToStoch M)).hom.hom =
      M.step.hom ∘ₖ Kernel.deterministic (fun x : M.state.obj ↦ (PUnit.unit, x))
        (measurable_const.prodMk measurable_id) := by
    rw [generatorStep_def, stoch_comp_hom_hom, stoch_leftUnitor_inv_hom]
    rfl
  ext x U _
  have hm := congrArg (fun κ ↦ κ x U) hm0
  rw [stoch_comp_hom_hom, stoch_whiskerRight_hom_hom, stoch_braiding_hom_hom,
    generatorTwoStep_def, stoch_comp_hom_hom, stoch_comp_hom_hom, stoch_tensorHom_hom_hom,
    hstepS]
  have hid : (𝟙 boolStoch : boolStoch ⟶ boolStoch).hom.hom = Kernel.id := rfl
  have ha : (α_ boolStoch boolStoch (borelGeneratorToStoch M).state).inv.hom.hom =
      Kernel.deterministic MeasurableEquiv.prodAssoc.symm (MeasurableEquiv.measurable _) := rfl
  rw [hid, ha]
  exact hm

private noncomputable def borelExchGeneratorToStoch
    (M : ExchangeableGenerator BorelStoch.{0} (BorelStoch.of Bool)) :
    ExchangeableGenerator Stoch.{0} boolStoch :=
  ⟨borelGeneratorToStoch M.toGenerator, isExchangeable_borelGeneratorToStoch M.exchangeable⟩

private lemma sampGeneratorBorelBool_step_hom :
    (sampGenerator (BorelStoch.of Bool)).step.hom = sampGeneratorStochBool.step.hom.hom := by
  ext p U _
  let q : ProbabilityMeasure Bool := p.2
  have hL : (sampGenerator (BorelStoch.of Bool)).step.hom p U =
      ((q : Measure Bool).prod (Measure.dirac q)) U := by
    have : IsMarkovKernel (TauCeti.Probability.samplingKernel (BorelStoch.of Bool).obj) := by
      change IsMarkovKernel (TauCeti.Probability.samplingKernel Bool)
      infer_instance
    rw [show (sampGenerator (BorelStoch.of Bool)).step =
        (statModelComb (samp (BorelStoch.of Bool))).step from rfl,
      statModelComb_step, BorelStoch.comp_hom, BorelStoch.comp_hom,
      BorelStoch.leftUnitor_hom_hom, BorelStoch.comul_hom, BorelStoch.tensorHom_hom,
      BorelStoch.id_hom, BorelStoch.samp_hom, Kernel.comp_apply,
      Kernel.deterministic_apply, Measure.dirac_bind (Kernel.measurable _), Kernel.comp_apply,
      Kernel.copy_apply, Measure.dirac_bind (Kernel.measurable _), Kernel.parallelComp_apply,
      Kernel.id_apply, TauCeti.Probability.samplingKernel_apply]
  have hR : sampGeneratorStochBool.step.hom.hom p U =
      ((q : Measure Bool).prod (Measure.dirac q)) U := by
    rw [statModelComb_step, stoch_comp_hom_hom, stoch_comp_hom_hom, stoch_leftUnitor_hom_hom,
      stoch_comul_hom_hom, stoch_tensorHom_hom_hom]
    have hid : (𝟙 (stochOf (ProbabilityMeasure Bool)) :
        stochOf (ProbabilityMeasure Bool) ⟶ stochOf (ProbabilityMeasure Bool)).hom.hom =
        Kernel.id := rfl
    rw [hid, stochOfKernel_hom_hom, Kernel.comp_apply, Kernel.deterministic_apply,
      Measure.dirac_bind (Kernel.measurable _), Kernel.comp_apply, Kernel.copy_apply,
      Measure.dirac_bind (Kernel.measurable _), Kernel.parallelComp_apply, Kernel.id_apply,
      TauCeti.Probability.samplingKernel_apply]
  exact hL.trans hR.symm

private lemma borelHom_comm_iff {M : Generator BorelStoch.{0} (BorelStoch.of Bool)}
    (f : M.state ⟶ BorelStoch.of (ProbabilityMeasure Bool)) :
    M.step ≫ (𝟙 (BorelStoch.of Bool) ⊗ₘ f) =
        (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ f) ≫ (sampGenerator (BorelStoch.of Bool)).step ↔
      (borelGeneratorToStoch M).step ≫
          (𝟙 boolStoch ⊗ₘ @stochOfKernel M.state.toStoch
            (stochOf (ProbabilityMeasure Bool)) f.hom f.isMarkov) =
        (𝟙 (𝟙_ Stoch.{0}) ⊗ₘ @stochOfKernel M.state.toStoch
            (stochOf (ProbabilityMeasure Bool)) f.hom f.isMarkov) ≫
          sampGeneratorStochBool.step := by
  have hidB : (𝟙 (𝟙_ BorelStoch.{0}) : 𝟙_ BorelStoch.{0} ⟶ 𝟙_ BorelStoch.{0}).hom = Kernel.id :=
    rfl
  have hidS : (𝟙 (𝟙_ Stoch.{0}) : 𝟙_ Stoch.{0} ⟶ 𝟙_ Stoch.{0}).hom.hom = Kernel.id := rfl
  have hidBool : (𝟙 boolStoch : boolStoch ⟶ boolStoch).hom.hom = Kernel.id := rfl
  constructor <;> intro h
  · have hc := congrArg BorelStoch.Hom.hom h
    rw [BorelStoch.comp_hom, BorelStoch.comp_hom, BorelStoch.tensorHom_hom,
      BorelStoch.id_hom, BorelStoch.tensorHom_hom, hidB, sampGeneratorBorelBool_step_hom] at hc
    dsimp only [borelGeneratorToStoch]
    ext p U _
    rw [stoch_comp_hom_hom, stoch_comp_hom_hom, stoch_tensorHom_hom_hom,
      stoch_tensorHom_hom_hom, hidBool, hidS]
    exact congrArg (fun κ ↦ κ p U) hc
  · dsimp only [borelGeneratorToStoch] at h
    have hc := congrArg (fun m ↦ m.hom.hom) h
    rw [stoch_comp_hom_hom, stoch_comp_hom_hom, stoch_tensorHom_hom_hom,
      stoch_tensorHom_hom_hom, hidBool, hidS] at hc
    have hc' : (Kernel.id ∥ₖ f.hom) ∘ₖ M.step.hom =
        sampGeneratorStochBool.step.hom.hom ∘ₖ (Kernel.id ∥ₖ f.hom) := hc
    ext p U _
    rw [BorelStoch.comp_hom, BorelStoch.comp_hom, BorelStoch.tensorHom_hom,
      BorelStoch.id_hom, BorelStoch.tensorHom_hom, hidB, sampGeneratorBorelBool_step_hom]
    exact congrArg (fun κ ↦ κ p U) hc'

private noncomputable def toSampExchBorelHom
    (M : ExchangeableGenerator BorelStoch.{0} (BorelStoch.of Bool)) :
    M ⟶ sampGeneratorExchBorelBool :=
  let fS : borelExchGeneratorToStoch M ⟶ sampGeneratorExchStochBool :=
    isTerminal_sampGeneratorExchStochBool.from (borelExchGeneratorToStoch M)
  let fB : M.state ⟶ BorelStoch.of (ProbabilityMeasure Bool) :=
    { hom := fS.hom.hom.hom, isMarkov := fS.hom.property }
  { hom := fB
    comm := (borelHom_comm_iff fB).mpr fS.comm }

/-- **Repaired Jacobs–Staton de Finetti terminality (`BorelStoch`)**: the nonparametric Boolean
sampling generator `sampGeneratorExchBorelBool` is terminal in the category
`ExchangeableGenerator BorelStoch.{0} (BorelStoch.of Bool)`. -/
noncomputable def isTerminal_sampGeneratorExchBorelBool :
    Limits.IsTerminal sampGeneratorExchBorelBool :=
  Limits.IsTerminal.ofUniqueHom toSampExchBorelHom fun M g ↦ by
    let gS : borelExchGeneratorToStoch M ⟶ sampGeneratorExchStochBool :=
      { hom := @stochOfKernel M.state.toStoch (stochOf (ProbabilityMeasure Bool))
          g.hom.hom g.hom.isMarkov
        comm := (borelHom_comm_iff g.hom).mp g.comm }
    refine ExchangeableGenerator.hom_ext (BorelStoch.hom_ext ?_)
    dsimp only [toSampExchBorelHom]
    exact congrArg (fun (m : borelExchGeneratorToStoch M ⟶ sampGeneratorExchStochBool) ↦
      m.hom.hom.hom) (isTerminal_sampGeneratorExchStochBool.hom_ext gS
        (isTerminal_sampGeneratorExchStochBool.from (borelExchGeneratorToStoch M)))

end Terminality

section PositiveWitness

/-- Non-degenerate 2-state Bernoulli mixture exchangeable generator in `BorelStoch.{0}`:
from state `false` it emits i.i.d. `Bernoulli(2/3)` bits, and from state `true` it emits i.i.d.
`Bernoulli(1/4)` bits. -/
noncomputable abbrev twoCoinMixtureExchBorel :
    ExchangeableGenerator BorelStoch.{0} (BorelStoch.of Bool) :=
  ⟨statModelComb (BorelStoch.ofMeasurable
      (X := BorelStoch.of Bool) (Y := BorelStoch.of (ProbabilityMeasure Bool))
      (fun b : Bool ↦ TauCeti.Probability.coinKernel
        (if b then ⟨1 / 4, by norm_num⟩ else ⟨2 / 3, by norm_num⟩))
      (measurable_of_countable (α := Bool) (β := ProbabilityMeasure Bool) _) ≫
      samp (BorelStoch.of Bool)),
    isExchangeable_statModelComb _⟩

/-- Positive witness of repaired Jacobs–Staton de Finetti terminality: `twoCoinMixtureExchBorel`
admits a unique morphism into `sampGeneratorExchBorelBool`. -/
theorem nonempty_unique_hom_twoCoinMixtureExchBorel :
    Nonempty (Unique (twoCoinMixtureExchBorel ⟶ sampGeneratorExchBorelBool)) :=
  ⟨{ default := isTerminal_sampGeneratorExchBorelBool.from twoCoinMixtureExchBorel
     uniq := fun f ↦ isTerminal_sampGeneratorExchBorelBool.hom_ext f _ }⟩

end PositiveWitness

end Papers.arxiv_2305_02826
