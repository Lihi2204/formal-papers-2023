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

public import Papers.arxiv_2305_02826.ExchangeableGenerators
public import TauCeti.Probability.DeFinetti.Correspondence

import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Ionescu–Tulcea Trajectory Kernels and Path Exchangeability

Constructs the infinite `Bool`-valued trajectory Markov kernel `pathKernel κ` of a stochastic
generator via Ionescu–Tulcea projective limits and proves that exchangeable generators in
`Stoch.{0}` induce exchangeable path laws (`exchangeableLaw_pathKernel`).

## Main declarations

* `pathKernel`: canonical `Bool`-valued trajectory Markov kernel induced by a one-step kernel
  `κ : Kernel S (Bool × S)`.
* `pathKernel_oneStep`: one-step head-tail unfolding of `pathKernel κ`.
* `map_prefixProj_succ_of_oneStep`: inductive `(n + 1)`-prefix law identity from one-step
  unfolding.
* `exchangeableLaw_pathKernel`: exchangeability of `pathKernel (generatorStep M).hom.hom s` for any
  exchangeable generator `M : Generator Stoch.{0} boolStoch`.
-/

public section

universe v u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

section TrajectoryKernel

private abbrev StepState (S : Type) (_ : ℕ) : Type := Bool × S

private instance instMeasurableSpaceStepState (S : Type) [MeasurableSpace S] (n : ℕ) :
    MeasurableSpace (StepState S n) :=
  inferInstanceAs (MeasurableSpace (Bool × S))

private noncomputable def stepTraj {S : Type} [MeasurableSpace S] (κ : Kernel S (Bool × S))
    (n : ℕ) : Kernel ((i : Finset.Iic n) → StepState S i) (StepState S (n + 1)) :=
  κ.comap (fun x ↦ (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)
    (measurable_snd.comp (measurable_pi_apply _))

private instance instIsMarkovStepTraj {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (stepTraj κ n) :=
  Kernel.IsMarkovKernel.comap _ _

private noncomputable def extStepKernel {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) (b : ℕ) :
    Kernel ((i : Finset.Iic b) → StepState S i) ((i : Finset.Iic (b + 1)) → StepState S i) :=
  (Kernel.id ×ₖ ((stepTraj κ b).map (MeasurableEquiv.piSingleton (X := StepState S) b))).map
    (IicProdIoc (X := StepState S) b (b + 1))

private lemma extStepKernel_apply {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] (b : ℕ)
    (u : (i : Finset.Iic b) → StepState S i) :
    extStepKernel κ b u =
      (κ (u ⟨b, Finset.mem_Iic.mpr le_rfl⟩).2).map fun y : Bool × S ↦
        IicProdIoc (X := StepState S) b (b + 1)
          (u, MeasurableEquiv.piSingleton (X := StepState S) b y) := by
  have hm := (MeasurableEquiv.piSingleton (X := StepState S) b).measurable
  rw [extStepKernel, Kernel.map_apply _ (measurable_IicProdIoc (X := StepState S)),
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Kernel.map_apply _ hm,
    Measure.map_map (measurable_IicProdIoc (X := StepState S)) measurable_prodMk_left,
    Measure.map_map ((measurable_IicProdIoc (X := StepState S)).comp measurable_prodMk_left) hm,
    stepTraj, Kernel.comap_apply]
  rfl

private def shiftIic (S : Type) (b : ℕ)
    (u : (i : Finset.Iic (b + 1)) → StepState S i) : (i : Finset.Iic b) → StepState S i :=
  fun i ↦ u ⟨i.1 + 1, Finset.mem_Iic.mpr (Nat.add_le_add_right (Finset.mem_Iic.mp i.2) 1)⟩

private lemma measurable_shiftIic (S : Type) [MeasurableSpace S] (b : ℕ) :
    Measurable (shiftIic S b) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private lemma shiftIic_IicProdIoc (S : Type) [MeasurableSpace S] (b : ℕ)
    (u : (i : Finset.Iic (b + 1)) → StepState S i) (y : Bool × S) :
    shiftIic S (b + 1) (IicProdIoc (X := StepState S) (b + 1) (b + 2)
        (u, MeasurableEquiv.piSingleton (X := StepState S) (b + 1) y)) =
      IicProdIoc (X := StepState S) b (b + 1)
        (shiftIic S b u, MeasurableEquiv.piSingleton (X := StepState S) b y) := by
  ext i <;>
  · have hi := Finset.mem_Iic.mp i.2
    simp only [shiftIic, IicProdIoc, MeasurableEquiv.piSingleton]
    split_ifs <;>
      first
      | rfl
      | omega
      | simp only [MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, eq_rec_constant]

private lemma partialTraj_shift {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ]
    (x₁ : (i : Finset.Iic 1) → StepState S i) :
    ∀ b : ℕ,
      (Kernel.partialTraj (stepTraj κ) 1 (b + 1) x₁).map (shiftIic S b) =
        Kernel.partialTraj (stepTraj κ) 0 b
          (fun _ : Finset.Iic 0 ↦ x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩)
  | 0 => by
      rw [Kernel.partialTraj_self, Kernel.partialTraj_self, Kernel.id_apply, Kernel.id_apply,
        Measure.map_dirac' (measurable_shiftIic S 0) x₁]
      congr 1
      ext ⟨i, hi⟩ <;>
        (have hi0 : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi); subst hi0; rfl)
  | b + 1 => by
      have hs : ∀ {a k : ℕ} (hak : a ≤ k) (x : (i : Finset.Iic a) → StepState S i),
          Kernel.partialTraj (stepTraj κ) a (k + 1) x =
            (Kernel.partialTraj (stepTraj κ) a k x).bind (extStepKernel κ k) := fun hak x ↦ by
        rw [Kernel.partialTraj_succ_of_le hak,
          Kernel.map_apply _ (measurable_IicProdIoc (X := StepState S)), Kernel.comp_apply,
          Measure.map_bind (Kernel.aemeasurable _)
            (measurable_IicProdIoc (X := StepState S)).aemeasurable]
        congr 1
        funext a
        rw [extStepKernel, Kernel.map_apply _ (measurable_IicProdIoc (X := StepState S))]
      rw [hs (by omega : 1 ≤ b + 1), hs (Nat.zero_le b),
        Measure.map_bind (Kernel.aemeasurable _) (measurable_shiftIic S (b + 1)).aemeasurable]
      have hext : ∀ u : (i : Finset.Iic (b + 1)) → StepState S i,
          (extStepKernel κ (b + 1) u).map (shiftIic S (b + 1)) =
            extStepKernel κ b (shiftIic S b u) := fun u ↦ by
        have hm' : Measurable (fun y : Bool × S ↦
            IicProdIoc (X := StepState S) (b + 1) (b + 2)
              (u, MeasurableEquiv.piSingleton (X := StepState S) (b + 1) y)) :=
          (measurable_IicProdIoc (X := StepState S)).comp
            (measurable_const.prodMk
              (MeasurableEquiv.piSingleton (X := StepState S) (b + 1)).measurable)
        rw [extStepKernel_apply κ (b + 1) u, extStepKernel_apply κ b (shiftIic S b u),
          Measure.map_map (measurable_shiftIic S (b + 1)) hm']
        simp_rw [Function.comp_def, shiftIic_IicProdIoc S b u]
        rfl
      simp_rw [hext]
      rw [← Measure.bind_map (measurable_shiftIic S b).aemeasurable
          (Kernel.measurable _).aemeasurable, partialTraj_shift κ x₁ b]

private lemma traj_shift {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ]
    (x₁ : (i : Finset.Iic 1) → StepState S i) :
    (Kernel.traj (stepTraj κ) 1 x₁).map (fun ω (k : ℕ) ↦ ω (k + 1)) =
      Kernel.traj (stepTraj κ) 0
        (fun _ : Finset.Iic 0 ↦ x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩) := by
  let y₀ : (i : Finset.Iic 0) → StepState S i := fun _ ↦ x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩
  have hshift : Measurable (fun (ω : (n : ℕ) → StepState S n) (k : ℕ) ↦ ω (k + 1)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  refine ((Kernel.isProjectiveLimit_trajFun (stepTraj κ) 0 y₀).unique ?_).symm
  rw [isProjectiveLimit_nat_iff
    (Kernel.isProjectiveMeasureFamily_partialTraj (κ := stepTraj κ) y₀)]
  intro b
  have hcomp : Preorder.frestrictLe b ∘ (fun (ω : (n : ℕ) → StepState S n) (k : ℕ) ↦ ω (k + 1)) =
      shiftIic S b ∘ Preorder.frestrictLe (b + 1) := rfl
  rw [inducedFamily_Iic, Measure.map_map (Preorder.measurable_frestrictLe b) hshift, hcomp,
    ← Measure.map_map (measurable_shiftIic S b) (Preorder.measurable_frestrictLe (b + 1)),
    Kernel.traj_map_frestrictLe_apply]
  exact partialTraj_shift κ x₁ b

private noncomputable def rawTrajAt {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] :
    Kernel (Bool × S) (ℕ → Bool × S) :=
  (Kernel.traj (stepTraj κ) 0).comap
    (fun (p : Bool × S) (_ : Finset.Iic 0) ↦ p)
    (measurable_pi_iff.mpr fun _ ↦ measurable_id)

private instance instIsMarkovRawTrajAt {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] :
    IsMarkovKernel (rawTrajAt κ) :=
  Kernel.IsMarkovKernel.comap _ _

private noncomputable def rawTraj {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] :
    Kernel S (ℕ → Bool × S) :=
  (rawTrajAt κ).comap (fun s : S ↦ (false, s)) (measurable_const.prodMk measurable_id)

private instance instIsMarkovRawTraj {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] :
    IsMarkovKernel (rawTraj κ) :=
  Kernel.IsMarkovKernel.comap _ _

/-- Canonical `Bool`-valued trajectory Markov kernel induced by a one-step kernel
`κ : Kernel S (Bool × S)` starting from initial state `(false, s)`. -/
noncomputable def pathKernel {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] :
    Kernel S (ℕ → Bool) :=
  (rawTraj κ).map fun (ω : ℕ → Bool × S) (k : ℕ) ↦ (ω (k + 1)).1

/-- `pathKernel κ` is a Markov kernel whenever `κ` is. -/
instance instIsMarkovPathKernel {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] :
    IsMarkovKernel (pathKernel κ) :=
  Kernel.IsMarkovKernel.map _
    (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply (k + 1)))

private lemma rawTrajAt_map_shift {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] (p : Bool × S) :
    (rawTrajAt κ p).map (fun (ω : ℕ → Bool × S) (k : ℕ) ↦ ω (k + 1)) =
      (κ p.2).bind (rawTrajAt κ) := by
  have hshift : Measurable (fun (ω : ℕ → Bool × S) (k : ℕ) ↦ ω (k + 1)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  have hcomp : Kernel.traj (stepTraj κ) 0 =
      (Kernel.traj (stepTraj κ) 1) ∘ₖ (Kernel.partialTraj (stepTraj κ) 0 1) :=
    (Kernel.traj_comp_partialTraj (κ := stepTraj κ) zero_le_one).symm
  nth_rw 1 [rawTrajAt]
  rw [Kernel.comap_apply, hcomp, Kernel.comp_apply,
    Measure.map_bind (Kernel.aemeasurable _) hshift.aemeasurable]
  have hterm : ∀ x₁ : (i : Finset.Iic 1) → StepState S i,
      (Kernel.traj (stepTraj κ) 1 x₁).map (fun ω k ↦ ω (k + 1)) =
        rawTrajAt κ (x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩) := fun x₁ ↦ by
    rw [traj_shift κ x₁]; rfl
  simp_rw [hterm]
  rw [← Measure.bind_map
    (measurable_pi_apply (⟨1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 1)).aemeasurable
    (rawTrajAt κ).measurable.aemeasurable]
  have h01 : ((Kernel.partialTraj (stepTraj κ) 0 1) (fun _ : Finset.Iic 0 ↦ p)).map
      (fun x₁ : (i : Finset.Iic 1) → StepState S i ↦ x₁ ⟨1, Finset.mem_Iic.mpr le_rfl⟩) =
      κ p.2 := by
    have hm := congrArg (fun k : Kernel ((i : Finset.Iic 0) → StepState S i) (Bool × S) ↦
        k (fun _ : Finset.Iic 0 ↦ p)) (Kernel.map_partialTraj_succ_self (κ := stepTraj κ) 0)
    simpa [Kernel.map_apply _ (measurable_pi_apply _), stepTraj, Kernel.comap_apply] using hm
  rw [h01]

private lemma rawTrajAt_ae_fst_zero {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] (p : Bool × S) :
    ∀ᵐ ω ∂rawTrajAt κ p, (ω 0).1 = p.1 := by
  have h0 : (fun ω : ℕ → Bool × S ↦ ω 0) =
      (fun x : (i : Finset.Iic 0) → StepState S i ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        Preorder.frestrictLe (π := StepState S) 0 := rfl
  have hcoord : (rawTrajAt κ p).map (fun ω : ℕ → Bool × S ↦ ω 0) = Measure.dirac p := by
    rw [rawTrajAt, Kernel.comap_apply, h0,
      ← Measure.map_map (measurable_pi_apply _) (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
      Measure.map_dirac' (measurable_pi_apply _) _]
  have hfst : (rawTrajAt κ p).map (Prod.fst ∘ (fun ω : ℕ → Bool × S ↦ ω 0)) =
      Measure.dirac p.1 := by
    rw [← Measure.map_map measurable_fst (measurable_pi_apply 0), hcoord,
      Measure.map_dirac' measurable_fst p]
  have hpre : {a : ℕ → Bool × S | ¬(a 0).1 = p.1} =
      (Prod.fst ∘ (fun ω : ℕ → Bool × S ↦ ω 0)) ⁻¹' {p.1}ᶜ := rfl
  rw [ae_iff, hpre, ← Measure.map_apply (measurable_fst.comp (measurable_pi_apply 0))
      (measurableSet_singleton p.1).compl,
    hfst, Measure.dirac_apply' _ (measurableSet_singleton p.1).compl]
  simp

/-- One-step unfolding of `pathKernel κ s` into the head observation and shifted tail
trajectory. -/
theorem pathKernel_oneStep {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) [IsMarkovKernel κ] (s : S) :
    (pathKernel κ s).map (fun η : ℕ → Bool ↦ (η 0, fun k : ℕ ↦ η (k + 1))) =
      (κ s).bind fun p : Bool × S ↦ (pathKernel κ p.2).map fun η' : ℕ → Bool ↦ (p.1, η') := by
  let proj : (ℕ → Bool × S) → (ℕ → Bool) := fun ω k ↦ (ω (k + 1)).1
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply (k + 1))
  let proj₀ : (ℕ → Bool × S) → (ℕ → Bool) := fun ω k ↦ (ω k).1
  have hproj₀ : Measurable proj₀ :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  let splitBool : (ℕ → Bool) → Bool × (ℕ → Bool) := fun η ↦ (η 0, fun k ↦ η (k + 1))
  have hsplitBool : Measurable splitBool :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
  let shiftRaw : (ℕ → Bool × S) → (ℕ → Bool × S) := fun ω k ↦ ω (k + 1)
  have hshiftRaw : Measurable shiftRaw :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
  let splitRaw : (ℕ → Bool × S) → Bool × (ℕ → Bool × S) := fun ω ↦ ((ω 0).1, shiftRaw ω)
  have hsplitRaw : Measurable splitRaw :=
    (measurable_fst.comp (measurable_pi_apply 0)).prodMk hshiftRaw
  have hcompL : splitBool ∘ proj = Prod.map id proj₀ ∘ splitRaw ∘ shiftRaw := by
    funext ω
    refine Prod.ext rfl ?_
    funext k
    simp [splitBool, proj, proj₀, splitRaw, shiftRaw, Nat.add_assoc]
  have hraw : ∀ s' : S, (rawTraj κ s').map shiftRaw = (κ s').bind (rawTrajAt κ) :=
    fun s' ↦ by simpa [rawTraj, Kernel.comap_apply] using rawTrajAt_map_shift κ (false, s')
  have hpath : ∀ s' : S, pathKernel κ s' = (rawTraj κ s').map proj :=
    fun s' ↦ by rw [pathKernel, Kernel.map_apply _ hproj]
  rw [hpath s, Measure.map_map hsplitBool hproj, hcompL,
    ← Function.comp_assoc (Prod.map id proj₀) splitRaw shiftRaw,
    ← Measure.map_map ((measurable_id.prodMap hproj₀).comp hsplitRaw) hshiftRaw, hraw s,
    Measure.map_bind (Kernel.aemeasurable _)
      ((measurable_id.prodMap hproj₀).comp hsplitRaw).aemeasurable]
  congr 1 with p
  have hae : splitRaw =ᵐ[rawTrajAt κ p] fun ω ↦ (p.1, shiftRaw ω) := by
    filter_upwards [rawTrajAt_ae_fst_zero κ p] with ω hω
    exact Prod.ext (by simp [splitRaw, hω]) rfl
  rw [← Measure.map_map (measurable_id.prodMap hproj₀) hsplitRaw, Measure.map_congr hae,
    show (fun ω : ℕ → Bool × S ↦ (p.1, shiftRaw ω)) = Prod.mk p.1 ∘ shiftRaw from rfl,
    ← Measure.map_map measurable_prodMk_left hshiftRaw,
    rawTrajAt_map_shift κ p, ← hraw p.2,
    Measure.map_map (measurable_id.prodMap hproj₀) measurable_prodMk_left,
    Measure.map_map ((measurable_id.prodMap hproj₀).comp measurable_prodMk_left) hshiftRaw,
    hpath p.2, show (fun η' : ℕ → Bool ↦ (p.1, η')) = Prod.mk p.1 from rfl,
    Measure.map_map measurable_prodMk_left hproj]
  rfl

private noncomputable def tensorPowBoolEquiv :
    ∀ n : ℕ, (TauCeti.tensorPow boolStoch n).obj ≃ᵐ (Fin n → Bool)
  | 0 =>
      { toFun := fun _ ↦ Fin.elim0
        invFun := fun _ ↦ PUnit.unit
        left_inv := fun ⟨⟩ ↦ rfl
        right_inv := fun _ ↦ Subsingleton.elim _ _
        measurable_toFun := measurable_const
        measurable_invFun := measurable_const }
  | n + 1 =>
      { toFun := fun p ↦ @Fin.cons n (fun _ ↦ Bool) p.1 (tensorPowBoolEquiv n p.2)
        invFun := fun w ↦ (w 0, (tensorPowBoolEquiv n).symm (Fin.tail w))
        left_inv := fun ⟨b, u⟩ ↦ by simp [Fin.tail_cons]
        right_inv := fun w ↦ by
          ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]
        measurable_toFun :=
          measurable_pi_iff.mpr fun i ↦
            Fin.cases (motive := fun i : Fin (n + 1) ↦
                Measurable (fun p : Bool × (TauCeti.tensorPow boolStoch n).obj ↦
                  @Fin.cons n (fun _ ↦ Bool) p.1 (tensorPowBoolEquiv n p.2) i))
              measurable_fst
              (fun j ↦ (measurable_pi_apply j).comp
                ((tensorPowBoolEquiv n).measurable.comp measurable_snd)) i
        measurable_invFun :=
          (measurable_pi_apply 0).prodMk
            ((tensorPowBoolEquiv n).symm.measurable.comp
              (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ)) }

/-- Inductive `(n + 1)`-prefix law identity for any measurable state-indexed path measure family
satisfying the one-step unfolding equation for `κ`. -/
theorem map_prefixProj_succ_of_oneStep {S : Type} [MeasurableSpace S]
    (κ : Kernel S (Bool × S)) (ν : S → Measure (ℕ → Bool))
    (hν_meas : Measurable ν)
    (hν : ∀ s, (ν s).map (fun η : ℕ → Bool ↦ (η 0, fun k : ℕ ↦ η (k + 1))) =
      (κ s).bind fun p : Bool × S ↦ (ν p.2).map fun η' : ℕ → Bool ↦ (p.1, η'))
    (n : ℕ) (s : S) :
    (ν s).map (TauCeti.Probability.prefixProj Bool (n + 1)) =
      (κ s).bind fun p : Bool × S ↦
        ((ν p.2).map (TauCeti.Probability.prefixProj Bool n)).map
          fun w : Fin n → Bool ↦ @Fin.cons n (fun _ ↦ Bool) p.1 w := by
  let consBool : Bool × (Fin n → Bool) → (Fin (n + 1) → Bool) :=
    fun p ↦ @Fin.cons n (fun _ ↦ Bool) p.1 p.2
  have hcons : TauCeti.Probability.prefixProj Bool (n + 1) =
      (consBool ∘ Prod.map id (TauCeti.Probability.prefixProj Bool n)) ∘
        (fun η : ℕ → Bool ↦ (η 0, fun k : ℕ ↦ η (k + 1))) := by
    ext η i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  have hmeas1 : Measurable consBool :=
    measurable_pi_iff.mpr fun i ↦
      Fin.cases (motive := fun i : Fin (n + 1) ↦ Measurable (fun p : Bool × (Fin n → Bool) ↦
          consBool p i))
        measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
  have hmeas2 : Measurable (Prod.map (id : Bool → Bool) (TauCeti.Probability.prefixProj Bool n)) :=
    measurable_fst.prodMk ((TauCeti.Probability.measurable_prefixProj n).comp measurable_snd)
  have hmeas3 : Measurable (fun η : ℕ → Bool ↦ (η 0, fun k : ℕ ↦ η (k + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
  have hkern : Measurable fun p : Bool × S ↦ (ν p.2).map fun η' : ℕ → Bool ↦ (p.1, η') := by
    have hite :
        (fun p : Bool × S ↦ (ν p.2).map fun η' : ℕ → Bool ↦ (p.1, η')) =
          fun p : Bool × S ↦ if p.1 then (ν p.2).map fun η' : ℕ → Bool ↦ (true, η')
            else (ν p.2).map fun η' : ℕ → Bool ↦ (false, η') := by
      ext p; cases p.1 <;> simp
    rw [hite]
    exact Measurable.ite (measurable_fst (measurableSet_singleton true))
      ((Measure.measurable_map _ (measurable_const.prodMk measurable_id)).comp
        (hν_meas.comp measurable_snd))
      ((Measure.measurable_map _ (measurable_const.prodMk measurable_id)).comp
        (hν_meas.comp measurable_snd))
  rw [hcons, ← Measure.map_map (hmeas1.comp hmeas2) hmeas3, hν s,
    Measure.map_bind hkern.aemeasurable (hmeas1.comp hmeas2).aemeasurable]
  congr 1 with p
  have hcons_p : (fun w : Fin n → Bool ↦ @Fin.cons n (fun _ ↦ Bool) p.1 w) =
      consBool ∘ Prod.mk p.1 := rfl
  rw [Measure.map_map (hmeas1.comp hmeas2) measurable_prodMk_left, hcons_p,
    Measure.map_map (hmeas1.comp measurable_prodMk_left)
      (TauCeti.Probability.measurable_prefixProj n)]
  rfl

private lemma marginalFst_generatorRun_zero {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {O : C} (M : Generator C O) :
    marginalFst (generatorRun M 0) = ε[M.state] := by
  rw [generatorRun_zero, marginalFst_def]
  change (λ_ M.state).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ ε[M.state]) ≫ (ρ_ (𝟙_ C)).hom = ε[M.state]
  rw [id_tensorHom, ← unitors_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma marginalFst_generatorRun_succ {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {O : C} (M : Generator C O) (n : ℕ) :
    marginalFst (generatorRun M (n + 1)) =
      generatorStep M ≫ (𝟙 O ⊗ₘ marginalFst (generatorRun M n)) := by
  rw [generatorRun_succ, marginalFst_def, Category.assoc, Category.assoc]
  have hassoc :
      (α_ O (TauCeti.tensorPow O n) M.state).inv ≫
          (𝟙 (O ⊗ TauCeti.tensorPow O n) ⊗ₘ ε[M.state]) ≫
          (ρ_ (O ⊗ TauCeti.tensorPow O n)).hom =
        𝟙 O ⊗ₘ ((𝟙 (TauCeti.tensorPow O n) ⊗ₘ ε[M.state]) ≫
          (ρ_ (TauCeti.tensorPow O n)).hom) := by
    rw [id_tensorHom, id_tensorHom, whiskerLeft_comp, ← Category.assoc]
    slice_lhs 1 2 => rw [← associator_inv_naturality_right]
    slice_lhs 2 3 =>
      rw [show (α_ O (TauCeti.tensorPow O n) (𝟙_ C)).inv ≫
          (ρ_ (O ⊗ TauCeti.tensorPow O n)).hom =
        O ◁ (ρ_ (TauCeti.tensorPow O n)).hom by monoidal_coherence]
    rw [id_tensorHom]
  rw [← Category.assoc, hassoc, ← id_tensorHom O (generatorRun M n),
    Category.assoc (generatorStep M), tensorHom_comp_tensorHom, Category.id_comp,
    ← marginalFst_def]

local instance instIsMarkovGeneratorStep (M : Generator Stoch.{0} boolStoch) :
    @IsMarkovKernel M.state.obj.carrier (Bool × M.state.obj.carrier)
      M.state.obj.str inferInstance (generatorStep M).hom.hom :=
  (generatorStep M).property

private lemma pathKernel_map_prefixProj (M : Generator Stoch.{0} boolStoch) :
    ∀ (n : ℕ) (s : M.state.obj),
      (pathKernel (generatorStep M).hom.hom s).map (TauCeti.Probability.prefixProj Bool n) =
        ((marginalFst (generatorRun M n)).hom.hom s).map (tensorPowBoolEquiv n)
  | 0, s => by
      have h1 : (pathKernel (generatorStep M).hom.hom s).map
          (TauCeti.Probability.prefixProj Bool 0) = Measure.dirac Fin.elim0 := by
        ext T _
        rcases Set.eq_empty_or_nonempty T with rfl | ⟨w, hw⟩
        · simp
        · have hTu : T = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
            rwa [Subsingleton.elim x Fin.elim0, ← Subsingleton.elim w Fin.elim0]
          subst hTu; simp
      have hdisc : (ε[M.state]).hom.hom = Kernel.discard M.state.obj := rfl
      rw [h1, marginalFst_generatorRun_zero, hdisc, Kernel.discard_apply,
        Measure.map_dirac' (tensorPowBoolEquiv 0).measurable PUnit.unit]
      rfl
  | n + 1, s => by
      let κ := (generatorStep M).hom.hom
      have : IsMarkovKernel κ := (generatorStep M).property
      rw [map_prefixProj_succ_of_oneStep κ (pathKernel κ) (pathKernel κ).measurable
        (pathKernel_oneStep κ) n s]
      have hih : ∀ p : Bool × M.state.obj,
          ((pathKernel κ p.2).map (TauCeti.Probability.prefixProj Bool n)).map
            (fun w : Fin n → Bool ↦ @Fin.cons n (fun _ ↦ Bool) p.1 w) =
          (((marginalFst (generatorRun M n)).hom.hom p.2).map (tensorPowBoolEquiv n)).map
            (fun w : Fin n → Bool ↦ @Fin.cons n (fun _ ↦ Bool) p.1 w) := fun p ↦ by
        rw [pathKernel_map_prefixProj M n p.2]
      simp_rw [hih]
      rw [marginalFst_generatorRun_succ M n, stoch_comp_hom_hom, stoch_tensorHom_hom_hom]
      have hid : (𝟙 boolStoch : boolStoch ⟶ boolStoch).hom.hom = Kernel.id := rfl
      rw [hid, Kernel.comp_apply,
        Measure.map_bind (Kernel.aemeasurable _) (tensorPowBoolEquiv (n +
          1)).measurable.aemeasurable]
      congr 1 with p
      have hmeas1 : Measurable (fun w : Fin n → Bool ↦ @Fin.cons n (fun _ ↦ Bool) p.1 w) :=
        measurable_pi_iff.mpr fun i ↦
          Fin.cases (motive := fun i : Fin (n + 1) ↦
              Measurable (fun w : Fin n → Bool ↦ @Fin.cons n (fun _ ↦ Bool) p.1 w i))
            measurable_const (fun j ↦ measurable_pi_apply j) i
      rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map (tensorPowBoolEquiv (n + 1)).measurable measurable_prodMk_left,
        Measure.map_map hmeas1 (tensorPowBoolEquiv n).measurable]
      rfl

private def adjSwapFin (n k : ℕ) (hk : k + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩

private def tensorPowAdjSwapFun :
    ∀ (n _k : ℕ), (TauCeti.tensorPow boolStoch n).obj → (TauCeti.tensorPow boolStoch n).obj
  | 0, _, x => x
  | 1, _, x => x
  | _ + 2, 0, p => (p.2.1, (p.1, p.2.2))
  | n + 2, k + 1, p => (p.1, tensorPowAdjSwapFun (n + 1) k p.2)

private lemma measurable_tensorPowAdjSwapFun :
    ∀ (n k : ℕ), Measurable (tensorPowAdjSwapFun n k)
  | 0, _ => measurable_id
  | 1, _ => measurable_id
  | _ + 2, 0 =>
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  | n + 2, k + 1 =>
      measurable_fst.prodMk ((measurable_tensorPowAdjSwapFun (n + 1) k).comp measurable_snd)

private lemma tensorPowAdjSwap_hom_hom :
    ∀ (n k : ℕ), (tensorPowAdjSwap boolStoch n k).hom.hom =
      Kernel.deterministic (tensorPowAdjSwapFun n k) (measurable_tensorPowAdjSwapFun n k)
  | 0, _ => by
      rw [tensorPowAdjSwap_zero]
      change Kernel.id = _
      rw [Kernel.id]
      exact Kernel.deterministic_congr rfl
  | 1, _ => by
      rw [tensorPowAdjSwap_one]
      change Kernel.id = _
      rw [Kernel.id]
      exact Kernel.deterministic_congr rfl
  | n + 2, 0 => by
      rw [tensorPowAdjSwap_succ_succ_zero, stoch_comp_hom_hom, stoch_comp_hom_hom,
        stoch_whiskerRight_hom_hom, stoch_braiding_hom_hom, Kernel.swap, Kernel.id]
      have ha1 : (α_ boolStoch boolStoch (TauCeti.tensorPow boolStoch n)).inv.hom.hom =
          Kernel.deterministic MeasurableEquiv.prodAssoc.symm (MeasurableEquiv.measurable _) := rfl
      have ha2 : (α_ boolStoch boolStoch (TauCeti.tensorPow boolStoch n)).hom.hom.hom =
          Kernel.deterministic MeasurableEquiv.prodAssoc (MeasurableEquiv.measurable _) := rfl
      rw [ha1, ha2, Kernel.deterministic_parallelComp_deterministic,
        Kernel.deterministic_comp_deterministic, Kernel.deterministic_comp_deterministic]
      exact Kernel.deterministic_congr rfl
  | n + 2, k + 1 => by
      rw [tensorPowAdjSwap_succ_succ_succ, stoch_whiskerLeft_hom_hom,
        tensorPowAdjSwap_hom_hom (n +
          1) k, Kernel.id, Kernel.deterministic_parallelComp_deterministic]
      exact Kernel.deterministic_congr rfl

private lemma tensorPowBoolEquiv_tensorPowAdjSwapFun :
    ∀ (n k : ℕ) (hk : k + 1 < n) (u : (TauCeti.tensorPow boolStoch n).obj),
      tensorPowBoolEquiv n (tensorPowAdjSwapFun n k u) =
        (tensorPowBoolEquiv n u) ∘ adjSwapFin n k hk
  | 0, _, hk, _ => by omega
  | 1, _, hk, _ => by omega
  | m + 2, 0, hk, (a, (b, u)) => by
      ext i
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ ?_) j) i
      · simp [tensorPowBoolEquiv, tensorPowAdjSwapFun, adjSwapFin]
      · simp [tensorPowBoolEquiv, tensorPowAdjSwapFun, adjSwapFin]
      · change tensorPowBoolEquiv m u r =
          (@Fin.cons (m + 1) (fun _ ↦ Bool) a
            (@Fin.cons m (fun _ ↦ Bool) b (tensorPowBoolEquiv m u)))
            (Equiv.swap ⟨0, by omega⟩ ⟨1, hk⟩ r.succ.succ)
        rw [Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega))
          (Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega))]
        rfl
  | m + 2, k + 1, hk, (a, u) => by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change a = (@Fin.cons (m + 1) (fun _ ↦ Bool) a (tensorPowBoolEquiv (m + 1) u))
          (Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ 0)
        rw [Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega))
          (Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega))]
        rfl
      · have hih := congrFun (tensorPowBoolEquiv_tensorPowAdjSwapFun (m + 1) k (by omega) u) j
        change tensorPowBoolEquiv (m + 1) (tensorPowAdjSwapFun (m + 1) k u) j =
          (@Fin.cons (m + 1) (fun _ ↦ Bool) a (tensorPowBoolEquiv (m + 1) u))
            (Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ j.succ)
        rw [hih]
        simp only [Function.comp_apply, adjSwapFin]
        have hswap : Equiv.swap (⟨k + 1, by omega⟩ : Fin (m + 2)) ⟨k + 2, hk⟩ j.succ =
            (Equiv.swap (⟨k, by omega⟩ : Fin (m + 1)) ⟨k + 1, by omega⟩ j).succ := by
          by_cases h1 : j.1 = k
          · have hjs : j.succ = ⟨k + 1, Nat.lt_of_succ_lt hk⟩ := Fin.ext (by simp [h1])
            rw [hjs]
            have hj : j = ⟨k, Nat.lt_of_succ_lt (Nat.succ_lt_succ_iff.mp hk)⟩ := Fin.ext h1
            rw [hj, Equiv.swap_apply_left, Equiv.swap_apply_left]
            exact Fin.ext (by simp)
          · by_cases h2 : j.1 = k + 1
            · have hjs : j.succ = ⟨k + 2, hk⟩ := Fin.ext (by simp [h2])
              rw [hjs]
              have hj : j = ⟨k + 1, Nat.succ_lt_succ_iff.mp hk⟩ := Fin.ext h2
              rw [hj, Equiv.swap_apply_right, Equiv.swap_apply_right]
              exact Fin.ext (by simp)
            · rw [Equiv.swap_apply_of_ne_of_ne
                  (Fin.ne_of_val_ne (by rw [Fin.val_succ]; dsimp only; omega))
                  (Fin.ne_of_val_ne (by rw [Fin.val_succ]; dsimp only; omega)),
                Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h1) (Fin.ne_of_val_ne h2)]
        rw [hswap]; rfl

private lemma perm_fin_induction {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    (h1 : P 1) (hmul : ∀ σ τ, P σ → P τ → P (σ * τ))
    (hadj : ∀ (k : ℕ) (hk : k + 1 < n), P (adjSwapFin n k hk)) :
    ∀ σ : Equiv.Perm (Fin n), P σ := by
  have hswap_lt : ∀ (d : ℕ) (i j : Fin n), i < j → j.1 - i.1 = d → P (Equiv.swap i j) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hij _
      by_cases h1d : j.1 = i.1 + 1
      · have heq : Equiv.swap i j = adjSwapFin n i.1 (by omega) := by
          rw [adjSwapFin]; congr 1; exact Fin.ext (by simp [h1d])
        rw [heq]; exact hadj i.1 (by omega)
      · let m : Fin n := ⟨j.1 - 1, by omega⟩
        have hm_eq : Equiv.swap m j = adjSwapFin n m.1 (by dsimp only [m]; omega) := by
          rw [adjSwapFin]; congr 1; exact Fin.ext (by dsimp only [m]; omega)
        have hconj : Equiv.swap i j = Equiv.swap m j * Equiv.swap i m * Equiv.swap m j := by
          have him_ne : i ≠ m := Fin.ne_of_val_ne (by dsimp only [m]; omega)
          have hmj_ne : m ≠ j := Fin.ne_of_val_ne (by dsimp only [m]; omega)
          have hij_ne : i ≠ j := hij.ne
          ext x
          simp only [Equiv.Perm.mul_apply]
          by_cases hxi : x = i
          · rw [hxi, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne him_ne hij_ne,
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hxm : x = m
            · rw [hxm, Equiv.swap_apply_of_ne_of_ne him_ne.symm hmj_ne, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hij_ne.symm hmj_ne.symm, Equiv.swap_apply_right]
            · by_cases hxj : x = j
              · rw [hxj, Equiv.swap_apply_right, Equiv.swap_apply_right,
                  Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne him_ne hij_ne]
              · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj,
                  Equiv.swap_apply_of_ne_of_ne hxm hxj,
                  Equiv.swap_apply_of_ne_of_ne hxi hxm,
                  Equiv.swap_apply_of_ne_of_ne hxm hxj]
        have him : i < m := by change i.1 < j.1 - 1; omega
        have hdi : m.1 - i.1 < d := by change (j.1 - 1) - i.1 < d; omega
        have hPm : P (Equiv.swap i m) := ih (m.1 - i.1) hdi i m him rfl
        have hPj : P (Equiv.swap m j) := hm_eq ▸ hadj m.1 (by dsimp only [m]; omega)
        rw [hconj]; exact hmul _ _ (hmul _ _ hPj hPm) hPj
  intro σ
  refine Equiv.Perm.swap_induction_on σ h1 fun τ x y hxy hτ ↦ hmul _ _ ?_ hτ
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hswap_lt _ x y hlt rfl
  · exact absurd rfl hxy
  · rw [Equiv.swap_comm]; exact hswap_lt _ y x hgt rfl

/-- For any exchangeable generator `M : Generator Stoch.{0} boolStoch` and initial state `s`,
the induced trajectory law `pathKernel (generatorStep M).hom.hom s` is exchangeable. -/
theorem exchangeableLaw_pathKernel {M : Generator Stoch.{0} boolStoch}
    (hM : IsExchangeableGenerator M) (s : M.state.obj) :
    TauCeti.Probability.ExchangeableLaw (pathKernel (generatorStep M).hom.hom s) := by
  let κ := (generatorStep M).hom.hom
  have : IsMarkovKernel κ := (generatorStep M).property
  let ρ : Measure (ℕ → Bool) := pathKernel κ s
  change TauCeti.Probability.ExchangeableLaw ρ
  rw [← TauCeti.Probability.pathLaw_coord ρ,
    ← TauCeti.Probability.exchangeable_iff_exchangeableLaw_pathLaw
      (fun i ↦ (measurable_pi_apply i).aemeasurable)]
  intro n σ
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.blockLaw_def]
  change ρ.map (fun η (i : Fin n) ↦ η (σ i).1) = ρ.map (TauCeti.Probability.prefixProj Bool n)
  have hcomp : (fun (η : ℕ → Bool) (i : Fin n) ↦ η (σ i).1) =
      (fun w : Fin n → Bool ↦ w ∘ σ) ∘ TauCeti.Probability.prefixProj Bool n := by
    ext η i; simp [TauCeti.Probability.prefixProj_apply]
  rw [hcomp, ← Measure.map_map (measurable_of_countable _)
    (TauCeti.Probability.measurable_prefixProj n)]
  refine perm_fin_induction
    (fun τ : Equiv.Perm (Fin n) ↦
      (ρ.map (TauCeti.Probability.prefixProj Bool n)).map (fun w : Fin n → Bool ↦ w ∘ τ) =
        ρ.map (TauCeti.Probability.prefixProj Bool n))
    (by simp)
    (fun τ₁ τ₂ h₁ h₂ ↦ by
      rw [show (fun w : Fin n → Bool ↦ w ∘ (τ₁ * τ₂)) = (fun w ↦ w ∘ τ₂) ∘ (fun w ↦ w ∘ τ₁)
        from rfl, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), h₁,
          h₂])
    (fun k hk ↦ ?_) σ
  rw [pathKernel_map_prefixProj M n s,
    Measure.map_map (measurable_of_countable _) (tensorPowBoolEquiv n).measurable]
  have heq : (fun w : Fin n → Bool ↦ w ∘ adjSwapFin n k hk) ∘ tensorPowBoolEquiv n =
      tensorPowBoolEquiv n ∘ tensorPowAdjSwapFun n k := by
    ext u i; exact congrFun (tensorPowBoolEquiv_tensorPowAdjSwapFun n k hk u).symm i
  rw [heq, ← Measure.map_map (tensorPowBoolEquiv n).measurable (measurable_tensorPowAdjSwapFun n k)]
  congr 1
  have hinv := congrArg (fun m : M.state ⟶ TauCeti.tensorPow boolStoch n ↦ m.hom.hom s)
    (marginalFst_generatorRun_comp_tensorPowAdjSwap hM n k)
  rw [stoch_comp_hom_hom, tensorPowAdjSwap_hom_hom, Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (measurable_tensorPowAdjSwapFun n k)] at hinv
  exact hinv

end TrajectoryKernel

end Papers.arxiv_2305_02826
