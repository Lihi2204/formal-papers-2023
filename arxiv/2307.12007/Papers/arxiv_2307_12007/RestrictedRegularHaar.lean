module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v3),
   https://arxiv.org/abs/2307.12007v3, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12007.ProductHaar

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.UrysohnsLemma

/-!
# Finite-Stage Regular Product Haar Measures and Coset-Glued Regular Restricted Haar Measures

This module builds on `Papers.arxiv_2307_12007.ProductHaar` to construct:
* `Papers.arxiv_2307_12007.finPiRegularHaar` and `Papers.arxiv_2307_12007.finsetPiRegularHaar`:
  regular Haar measures on finite products `∀ i : Fin n, X i` and `∀ ν : S, G ν` with pure-tensor
  Fubini factorization for continuous integrable functions without countability or
  second-countability hypotheses.
* `Papers.arxiv_2307_12007.restrictedRegularHaar`: regular left Haar measure on a locally compact
  Hausdorff topological group `G₀` glued from a regular Haar measure `μ₀` on an open subgroup
  `U₀ ≤ G₀` via Riesz–Markov–Kakutani.
* Directed open exhaustion theorems for regular measures (`tendsto_integral_directed_of_regular`,
  `lintegral_eq_iSup_directed_of_continuous_of_regular`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2307_12007

/-! ### Section 1: Regular Finite-Product Haar Measures (`Fin n` and `Finset I`) -/

section FinsetPiRegularHaar

private def finSuccPiMulEquiv {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, Group (X i)]
    [∀ i, TopologicalSpace (X i)] :
    X 0 × (∀ i : Fin n, X i.succ) ≃ₜ* (∀ i : Fin (n + 1), X i) where
  toFun p := Fin.cases p.1 p.2
  invFun x := (x 0, fun i ↦ x i.succ)
  left_inv p := by ext <;> simp
  right_inv x := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_mul' p q := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  continuous_toFun := continuous_pi fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · exact continuous_fst
    · intro j; exact (continuous_apply j).comp continuous_snd
  continuous_invFun :=
    (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)

private lemma continuous_finset_prod' {X ι : Type*} {M : Type*} [TopologicalSpace X]
    [CommMonoid M] [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cast_mul_pi {α : Type*} {P : α → Type*} [∀ a, Mul (P a)] {a b : α}
    (h : a = b) (x y : P a) :
    cast (congrArg P h) (x * y) = cast (congrArg P h) x * cast (congrArg P h) y := by
  cases h; rfl

private lemma app_cast_pi {α β : Type*} {P : α → Type*} (f : ∀ a, P a → β) {a b : α}
    (h : a = b) (x : P a) : f b (cast (congrArg P h) x) = f a x := by
  cases h; rfl

private def finPiRegularHaarAux : ∀ (n : ℕ) (X : Fin n → Type*) [∀ i, Group (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, LocallyCompactSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsHaarMeasure (ν i)],
    { m : @Measure (∀ i : Fin n, X i) (borel (∀ i : Fin n, X i)) //
      @IsFiniteMeasureOnCompacts _ (borel _) _ m }
  | 0, X, _, _, _, _, _, _, _, _ =>
      let _ : MeasurableSpace (∀ i : Fin 0, X i) := borel (∀ i : Fin 0, X i)
      ⟨Measure.dirac default, inferInstance⟩
  | n + 1, X, _, _, _, _, _, _, ν, _ =>
      let _ : MeasurableSpace (∀ i : Fin (n + 1), X i) := borel _
      let _ : BorelSpace (∀ i : Fin (n + 1), X i) := ⟨rfl⟩
      let _ : MeasurableSpace (∀ i : Fin n, X i.succ) := borel _
      let _ : BorelSpace (∀ i : Fin n, X i.succ) := ⟨rfl⟩
      let _ : MeasurableSpace (X 0 × ∀ i : Fin n, X i.succ) := borel _
      let _ : BorelSpace (X 0 × ∀ i : Fin n, X i.succ) := ⟨rfl⟩
      let m_sub := finPiRegularHaarAux n (fun i ↦ X i.succ) (fun i ↦ ν i.succ)
      let _ : @IsFiniteMeasureOnCompacts _ (borel _) _ m_sub.1 := m_sub.2
      let m_prod := prodRegularHaar (ν 0) m_sub.1
      let e := (finSuccPiMulEquiv X).toHomeomorph
      ⟨Measure.map e m_prod, by
        refine ⟨fun K hK ↦ ?_⟩
        rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
        exact (e.isCompact_preimage.mpr hK).measure_lt_top⟩

/-- Regular product Haar measure on `∀ i : Fin n, X i` equipped with `borel (∀ i : Fin n, X i)`. -/
@[nolint defsWithUnderscore]
def finPiRegularHaar (n : ℕ) (X : Fin n → Type*) [∀ i, Group (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, LocallyCompactSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsHaarMeasure (ν i)] :
    @Measure (∀ i : Fin n, X i) (borel (∀ i : Fin n, X i)) :=
  (finPiRegularHaarAux n X ν).1

instance isFiniteMeasureOnCompacts_finPiRegularHaar (n : ℕ) (X : Fin n → Type*)
    [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, LocallyCompactSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsHaarMeasure (ν i)] :
    @IsFiniteMeasureOnCompacts _ (borel _) _ (finPiRegularHaar n X ν) :=
  (finPiRegularHaarAux n X ν).2

private lemma regular_and_isHaar_finPiRegularHaar : ∀ (n : ℕ) (X : Fin n → Type*)
    [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalGroup (X i)]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsHaarMeasure (ν i)],
    @Measure.Regular _ (borel _) _ (finPiRegularHaar n X ν) ∧
      @IsHaarMeasure _ _ _ (borel _) (finPiRegularHaar n X ν)
  | 0, X, _, _, _, _, _, _, _, _, _ => by
      let _ : MeasurableSpace (∀ i : Fin 0, X i) := borel _
      have _ : BorelSpace (∀ i : Fin 0, X i) := ⟨rfl⟩
      have huniq : Subsingleton (∀ i : Fin 0, X i) := ⟨fun a b ↦ by ext i; exact i.elim0⟩
      refine ⟨?_, ?_⟩
      · dsimp only [finPiRegularHaar, finPiRegularHaarAux]
        exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (Measure.dirac default)
      · refine
          { lt_top_of_isCompact := fun K _ ↦ by
              dsimp only [finPiRegularHaar, finPiRegularHaarAux]
              exact measure_lt_top (Measure.dirac default) K
            map_mul_left_eq_self := fun g ↦ by
              classical
              dsimp only [finPiRegularHaar, finPiRegularHaarAux]
              ext s hs
              rw [Measure.map_apply (continuous_const_mul g).measurable hs,
                Measure.dirac_apply' _ (hs.preimage (continuous_const_mul g).measurable),
                Measure.dirac_apply' _ hs, Set.indicator_apply, Set.indicator_apply,
                Set.mem_preimage, Subsingleton.elim (g * default) default]
            open_pos := fun U _ ⟨x, hx⟩ ↦ by
              dsimp only [finPiRegularHaar, finPiRegularHaarAux]
              rw [Measure.dirac_apply_of_mem (Subsingleton.elim default x ▸ hx)]
              exact one_ne_zero }
  | n + 1, X, _, _, _, _, _, _, _, ν, _ => by
      let _ : MeasurableSpace (∀ i : Fin (n + 1), X i) := borel _
      have _ : BorelSpace (∀ i : Fin (n + 1), X i) := ⟨rfl⟩
      let _ : MeasurableSpace (∀ i : Fin n, X i.succ) := borel _
      have _ : BorelSpace (∀ i : Fin n, X i.succ) := ⟨rfl⟩
      let _ : MeasurableSpace (X 0 × ∀ i : Fin n, X i.succ) := borel _
      have _ : BorelSpace (X 0 × ∀ i : Fin n, X i.succ) := ⟨rfl⟩
      have ih := regular_and_isHaar_finPiRegularHaar n (fun i ↦ X i.succ) (fun i ↦ ν i.succ)
      have _ := ih.1
      dsimp only [finPiRegularHaar, finPiRegularHaarAux]
      let m_sub := finPiRegularHaarAux n (fun i ↦ X i.succ) (fun i ↦ ν i.succ)
      let _ : @IsFiniteMeasureOnCompacts _ (borel _) _ m_sub.1 := m_sub.2
      have _ : IsHaarMeasure m_sub.1 := ih.2
      refine ⟨Regular.map (μ := prodRegularHaar (ν 0) m_sub.1) (finSuccPiMulEquiv X).toHomeomorph,
        (finSuccPiMulEquiv X).isHaarMeasure_map (prodRegularHaar (ν 0) m_sub.1)⟩

lemma regular_finPiRegularHaar (n : ℕ) (X : Fin n → Type*) [∀ i, Group (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalGroup (X i)] [∀ i, LocallyCompactSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsHaarMeasure (ν i)] :
    @Measure.Regular _ (borel _) _ (finPiRegularHaar n X ν) :=
  (regular_and_isHaar_finPiRegularHaar n X ν).1

lemma isHaarMeasure_finPiRegularHaar (n : ℕ) (X : Fin n → Type*) [∀ i, Group (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalGroup (X i)] [∀ i, LocallyCompactSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsHaarMeasure (ν i)] :
    @IsHaarMeasure _ _ _ (borel _) (finPiRegularHaar n X ν) :=
  (regular_and_isHaar_finPiRegularHaar n X ν).2

lemma integrable_and_integral_finPiRegularHaar_prod :
    ∀ (n : ℕ) (X : Fin n → Type*) [∀ i, Group (X i)]
      [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalGroup (X i)]
      [∀ i, LocallyCompactSpace (X i)] [∀ i, T2Space (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
      (ν : ∀ i, Measure (X i)) [∀ i, IsHaarMeasure (ν i)]
      (f : ∀ i, X i → ℂ) (_ : ∀ i, Continuous (f i)) (_ : ∀ i, Integrable (f i) (ν i)),
      let _ : MeasurableSpace (∀ i : Fin n, X i) := borel _
      Integrable (fun x : ∀ i, X i ↦ ∏ i, f i (x i)) (finPiRegularHaar n X ν) ∧
        (∫ x : ∀ i, X i, ∏ i, f i (x i) ∂(finPiRegularHaar n X ν)) = ∏ i, ∫ y, f i y ∂ν i
  | 0, X, _, _, _, _, _, _, _, ν, _, f, _, _ => by
      let _ : MeasurableSpace (∀ i : Fin 0, X i) := borel _
      dsimp only [finPiRegularHaar, finPiRegularHaarAux]
      simp only [Fin.prod_univ_zero]
      exact ⟨integrable_dirac (by norm_num), by rw [integral_dirac]⟩
  | n + 1, X, _, _, _, _, _, _, _, ν, _, f, hf_cont, hf_int => by
      let _ : MeasurableSpace (∀ i : Fin (n + 1), X i) := borel _
      have _ : BorelSpace (∀ i : Fin (n + 1), X i) := ⟨rfl⟩
      let _ : MeasurableSpace (∀ i : Fin n, X i.succ) := borel _
      have _ : BorelSpace (∀ i : Fin n, X i.succ) := ⟨rfl⟩
      let _ : MeasurableSpace (X 0 × ∀ i : Fin n, X i.succ) := borel _
      have _ : BorelSpace (X 0 × ∀ i : Fin n, X i.succ) := ⟨rfl⟩
      have _ := isHaarMeasure_finPiRegularHaar n (fun i ↦ X i.succ) (fun i ↦ ν i.succ)
      obtain ⟨ih_int, ih_eq⟩ := integrable_and_integral_finPiRegularHaar_prod n
        (fun i ↦ X i.succ) (fun i ↦ ν i.succ) (fun i ↦ f i.succ)
        (fun i ↦ hf_cont i.succ) (fun i ↦ hf_int i.succ)
      let g_tail : (∀ i : Fin n, X i.succ) → ℂ := fun y ↦ ∏ i : Fin n, f i.succ (y i)
      have hg_cont : Continuous g_tail :=
        continuous_finset_prod' Finset.univ _ fun i _ ↦ (hf_cont i.succ).comp (continuous_apply i)
      obtain ⟨hp_int, hp_eq⟩ := integrable_and_integral_prodRegularHaar_mul (ν 0)
        (finPiRegularHaar n (fun i ↦ X i.succ) (fun i ↦ ν i.succ))
        (hf_cont 0) (hf_int 0) hg_cont ih_int
      let e := (finSuccPiMulEquiv X).toHomeomorph
      have he_eq : (fun p : X 0 × (∀ i : Fin n, X i.succ) ↦
          ∏ i : Fin (n + 1), f i (e p i)) = fun p ↦ f 0 p.1 * g_tail p.2 := by
        ext p; simp [e, finSuccPiMulEquiv, Fin.prod_univ_succ, g_tail]
      have h_emb := e.measurableEmbedding
      have hm_eq : finPiRegularHaar (n + 1) X ν =
          Measure.map e (prodRegularHaar (ν 0)
            (finPiRegularHaar n (fun i ↦ X i.succ) (fun i ↦ ν i.succ))) := rfl
      refine ⟨?_, ?_⟩
      · rw [hm_eq, h_emb.integrable_map_iff]
        simpa only [Function.comp_def, he_eq] using hp_int
      · rw [hm_eq, h_emb.integral_map, he_eq, hp_eq, ih_eq, Fin.prod_univ_succ]

private def finsetPiFinMulEquiv {I : Type*} {G : I → Type*} [∀ ν, Group (G ν)]
    [∀ ν, TopologicalSpace (G ν)] (S : Finset I) :
    (∀ k : Fin S.card, G (S.equivFin.symm k)) ≃ₜ* (∀ ν : S, G ν) :=
  let h := Homeomorph.piCongrLeft (Y := fun ν : S ↦ G ν.1) S.equivFin.symm
  { toFun := h
    invFun := h.symm
    left_inv := h.left_inv
    right_inv := h.right_inv
    continuous_toFun := h.continuous
    continuous_invFun := h.continuous_invFun
    map_mul' := fun f g ↦ by
      ext ν
      change h (f * g) ν = h f ν * h g ν
      simp only [h, Homeomorph.piCongrLeft_apply, Equiv.piCongrLeft'_symm_apply,
        Equiv.symm_symm, eqRec_eq_cast, Pi.mul_apply]
      exact cast_mul_pi (congrArg (fun ν : S ↦ ν.1) (S.equivFin.symm_apply_apply ν))
        (f (S.equivFin ν)) (g (S.equivFin ν)) }

/-- Regular finite-product Haar measure on `∀ ν : S, G ν` (`borel (∀ ν : S, G ν)`). -/
@[nolint defsWithUnderscore]
def finsetPiRegularHaar {I : Type*} {G : I → Type*} [∀ ν, Group (G ν)]
    [∀ ν, TopologicalSpace (G ν)] [∀ ν, LocallyCompactSpace (G ν)] [∀ ν, T2Space (G ν)]
    [∀ ν, MeasurableSpace (G ν)] [∀ ν, BorelSpace (G ν)]
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)] (S : Finset I) :
    @Measure (∀ ν : S, G ν) (borel (∀ ν : S, G ν)) :=
  let _ : MeasurableSpace (∀ k : Fin S.card, G (S.equivFin.symm k)) := borel _
  let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
  Measure.map (finsetPiFinMulEquiv S)
    (finPiRegularHaar S.card (fun k ↦ G (S.equivFin.symm k)) (fun k ↦ μ (S.equivFin.symm k)))

lemma regular_finsetPiRegularHaar {I : Type*} {G : I → Type*} [∀ ν, Group (G ν)]
    [∀ ν, TopologicalSpace (G ν)] [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, MeasurableSpace (G ν)] [∀ ν, BorelSpace (G ν)]
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)] (S : Finset I) :
    @Measure.Regular _ (borel _) _ (finsetPiRegularHaar μ S) := by
  let _ : MeasurableSpace (∀ k : Fin S.card, G (S.equivFin.symm k)) := borel _
  have _ : BorelSpace (∀ k : Fin S.card, G (S.equivFin.symm k)) := ⟨rfl⟩
  let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
  have _ : BorelSpace (∀ ν : S, G ν) := ⟨rfl⟩
  have _ := regular_finPiRegularHaar S.card (fun k ↦ G (S.equivFin.symm k))
    (fun k ↦ μ (S.equivFin.symm k))
  exact Regular.map (finsetPiFinMulEquiv S).toHomeomorph

lemma isHaarMeasure_finsetPiRegularHaar {I : Type*} {G : I → Type*} [∀ ν, Group (G ν)]
    [∀ ν, TopologicalSpace (G ν)] [∀ ν, IsTopologicalGroup (G ν)] [∀ ν, LocallyCompactSpace (G ν)]
    [∀ ν, T2Space (G ν)] [∀ ν, MeasurableSpace (G ν)] [∀ ν, BorelSpace (G ν)]
    (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)] (S : Finset I) :
    @IsHaarMeasure _ _ _ (borel _) (finsetPiRegularHaar μ S) := by
  let _ : MeasurableSpace (∀ k : Fin S.card, G (S.equivFin.symm k)) := borel _
  have _ : BorelSpace (∀ k : Fin S.card, G (S.equivFin.symm k)) := ⟨rfl⟩
  let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
  have _ : BorelSpace (∀ ν : S, G ν) := ⟨rfl⟩
  have _ := isHaarMeasure_finPiRegularHaar S.card (fun k ↦ G (S.equivFin.symm k))
    (fun k ↦ μ (S.equivFin.symm k))
  dsimp only [finsetPiRegularHaar]
  exact (finsetPiFinMulEquiv (G := G) S).isHaarMeasure_map _

theorem integrable_and_integral_finsetPiRegularHaar_prod {I : Type*} {G : I → Type*}
    [∀ ν, Group (G ν)] [∀ ν, TopologicalSpace (G ν)] [∀ ν, IsTopologicalGroup (G ν)]
    [∀ ν, LocallyCompactSpace (G ν)] [∀ ν, T2Space (G ν)] [∀ ν, MeasurableSpace (G ν)]
    [∀ ν, BorelSpace (G ν)] (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (S : Finset I) (f : ∀ ν, G ν → ℂ) (hf_cont : ∀ ν ∈ S, Continuous (f ν))
    (hf_int : ∀ ν ∈ S, Integrable (f ν) (μ ν)) :
    let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
    Integrable (fun x : ∀ ν : S, G ν ↦ ∏ ν : S, f ν.1 (x ν)) (finsetPiRegularHaar μ S) ∧
      (∫ x : ∀ ν : S, G ν, ∏ ν : S, f ν.1 (x ν) ∂(finsetPiRegularHaar μ S)) =
        ∏ ν ∈ S, ∫ y, f ν y ∂μ ν := by
  let _ : MeasurableSpace (∀ k : Fin S.card, G (S.equivFin.symm k)) := borel _
  have _ : BorelSpace (∀ k : Fin S.card, G (S.equivFin.symm k)) := ⟨rfl⟩
  let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
  have _ : BorelSpace (∀ ν : S, G ν) := ⟨rfl⟩
  obtain ⟨h_int, h_eq⟩ := integrable_and_integral_finPiRegularHaar_prod S.card
    (fun k ↦ G (S.equivFin.symm k)) (fun k ↦ μ (S.equivFin.symm k))
    (fun k ↦ f (S.equivFin.symm k))
    (fun k ↦ hf_cont _ (S.equivFin.symm k).2)
    (fun k ↦ hf_int _ (S.equivFin.symm k).2)
  let e := finsetPiFinMulEquiv (G := G) S
  have he_app : ∀ x (ν : S), e x ν =
      Homeomorph.piCongrLeft (Y := fun ν : S ↦ G ν.1) S.equivFin.symm x ν := fun _ _ ↦ rfl
  have he_eq : (fun x : ∀ k : Fin S.card, G (S.equivFin.symm k) ↦
      ∏ ν : S, f ν.1 (e x ν)) = fun x ↦ ∏ k : Fin S.card, f (S.equivFin.symm k) (x k) := by
    ext x
    refine Fintype.prod_equiv S.equivFin
      (fun ν : S ↦ f ν.1 (e x ν))
      (fun k : Fin S.card ↦ f (S.equivFin.symm k) (x k)) fun ν ↦ ?_
    rw [he_app, Homeomorph.piCongrLeft_apply]
    simp only [Equiv.piCongrLeft'_symm_apply, Equiv.symm_symm, eqRec_eq_cast]
    exact app_cast_pi (fun ν' : S ↦ f ν'.1) (S.equivFin.symm_apply_apply ν) (x (S.equivFin ν))
  have hprod_rhs : (∏ k : Fin S.card, ∫ y, f (S.equivFin.symm k) y ∂μ (S.equivFin.symm k)) =
      ∏ ν ∈ S, ∫ y, f ν y ∂μ ν := by
    rw [← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv S.equivFin.symm _ _ fun _ ↦ rfl
  have h_emb := e.toHomeomorph.measurableEmbedding
  have h_map_eq : (⇑e : (∀ k : Fin S.card, G (S.equivFin.symm k)) → (∀ ν : S, G ν)) =
      ⇑e.toHomeomorph := rfl
  have he_hom : (fun x : ∀ k : Fin S.card, G (S.equivFin.symm k) ↦
      ∏ ν : S, f ν.1 (e.toHomeomorph x ν)) =
      fun x ↦ ∏ ν : S, f ν.1 (e x ν) := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [finsetPiRegularHaar]
    rw [h_map_eq, h_emb.integrable_map_iff (g := fun x : ∀ ν : S, G ν ↦ ∏ ν : S, f ν.1 (x ν))]
    simpa only [Function.comp_def, he_hom, he_eq] using h_int
  · dsimp only [finsetPiRegularHaar]
    rw [h_map_eq, integral_map e.continuous.aemeasurable
      (continuous_finset_prod' Finset.univ _ fun ν _ ↦
        (hf_cont ν.1 ν.2).comp (continuous_apply ν)).aestronglyMeasurable]
    simpa only [he_hom, he_eq, hprod_rhs] using h_eq

theorem lintegral_finsetPiRegularHaar_eNorm_prod {I : Type*} {G : I → Type*}
    [∀ ν, Group (G ν)] [∀ ν, TopologicalSpace (G ν)] [∀ ν, IsTopologicalGroup (G ν)]
    [∀ ν, LocallyCompactSpace (G ν)] [∀ ν, T2Space (G ν)] [∀ ν, MeasurableSpace (G ν)]
    [∀ ν, BorelSpace (G ν)] (μ : ∀ ν, Measure (G ν)) [∀ ν, IsHaarMeasure (μ ν)]
    (S : Finset I) (f : ∀ ν, G ν → ℂ) (hf_cont : ∀ ν ∈ S, Continuous (f ν))
    (hf_int : ∀ ν ∈ S, Integrable (f ν) (μ ν)) :
    (@lintegral _ (borel _) (finsetPiRegularHaar μ S)
        fun x : ∀ ν : S, G ν ↦ ‖∏ ν : S, f ν.1 (x ν)‖ₑ) =
      ∏ ν ∈ S, ∫⁻ y, ‖f ν y‖ₑ ∂μ ν := by
  let _ : MeasurableSpace (∀ ν : S, G ν) := borel _
  have _ : BorelSpace (∀ ν : S, G ν) := ⟨rfl⟩
  let g : ∀ ν, G ν → ℂ := fun ν x ↦ (‖f ν x‖ : ℂ)
  have hg_cont : ∀ ν ∈ S, Continuous (g ν) :=
    fun ν hν ↦ Complex.continuous_ofReal.comp (hf_cont ν hν).norm
  have hg_int : ∀ ν ∈ S, Integrable (g ν) (μ ν) :=
    fun ν hν ↦ (hf_int ν hν).norm.ofReal
  obtain ⟨hp_int, hp_eq⟩ := integrable_and_integral_finsetPiRegularHaar_prod μ S g hg_cont hg_int
  have hprod_re :
      ∫ x : ∀ ν : S, G ν, ∏ ν : S, ‖f ν.1 (x ν)‖ ∂(finsetPiRegularHaar μ S) =
        ∏ ν ∈ S, ∫ y, ‖f ν y‖ ∂μ ν := by
    have hL : ∫ x : ∀ ν : S, G ν, ∏ ν : S, g ν.1 (x ν) ∂(finsetPiRegularHaar μ S) =
        ((∫ x : ∀ ν : S, G ν, ∏ ν : S, ‖f ν.1 (x ν)‖ ∂(finsetPiRegularHaar μ S) : ℝ) : ℂ) := by
      simp_rw [g, ← Complex.ofReal_prod]; exact integral_ofReal
    have hR : ∏ ν ∈ S, ∫ y, g ν y ∂μ ν = ((∏ ν ∈ S, ∫ y, ‖f ν y‖ ∂μ ν : ℝ) : ℂ) := by
      have hr : ∀ ν, ∫ y, (‖f ν y‖ : ℂ) ∂μ ν = ((∫ y, ‖f ν y‖ ∂μ ν : ℝ) : ℂ) :=
        fun _ ↦ integral_ofReal
      simp_rw [g, hr, Complex.ofReal_prod]
    rw [hL, hR] at hp_eq
    exact Complex.ofReal_injective hp_eq
  have h_eprod : (fun x : ∀ ν : S, G ν ↦ ‖∏ ν : S, f ν.1 (x ν)‖ₑ) =
      fun x ↦ ENNReal.ofReal (∏ ν : S, ‖f ν.1 (x ν)‖) := by
    ext x; rw [← ofReal_norm, norm_prod]
  have hnorm_int : Integrable (fun x : ∀ ν : S, G ν ↦ ∏ ν : S, ‖f ν.1 (x ν)‖)
      (finsetPiRegularHaar μ S) := by
    refine ⟨(continuous_finset_prod' Finset.univ _ fun ν _ ↦
      (hf_cont ν.1 ν.2).norm.comp (continuous_apply ν)).aestronglyMeasurable, ?_⟩
    have h_en : ∫⁻ x : ∀ ν : S, G ν, ‖∏ ν : S, ‖f ν.1 (x ν)‖‖ₑ ∂(finsetPiRegularHaar μ S) =
        ∫⁻ x : ∀ ν : S, G ν, ‖∏ ν : S, g ν.1 (x ν)‖ₑ ∂(finsetPiRegularHaar μ S) := by
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm,
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      simp [g]
    rw [HasFiniteIntegral, h_en]
    exact hp_int.hasFiniteIntegral
  rw [h_eprod, ← ofReal_integral_eq_lintegral_ofReal hnorm_int
      (.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
    hprod_re, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  simp_rw [← ofReal_norm]
  exact ofReal_integral_eq_lintegral_ofReal (hf_int ν ‹_›).norm
    (.of_forall fun _ ↦ norm_nonneg _)

end FinsetPiRegularHaar

/-! ### Section 2: Regular Glued Restricted Haar Measure and Directed Open Exhaustion -/

section RestrictedRegularHaar

private lemma openSubgroup_isClosed {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀)) :
    IsClosed (U₀ : Set G₀) :=
  OpenSubgroup.isClosed ⟨U₀, hU₀⟩

private lemma compact_subset_finite_cosets {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀))
    {K : Set G₀} (hK : IsCompact K) :
    ∃ t : Finset (G₀ ⧸ U₀), K ⊆ ⋃ q ∈ t, (Quotient.out q * ·) '' (U₀ : Set G₀) := by
  have hcov : K ⊆ ⋃ q : G₀ ⧸ U₀, (Quotient.out q * ·) '' (U₀ : Set G₀) := by
    intro g _
    let q : G₀ ⧸ U₀ := QuotientGroup.mk g
    refine mem_iUnion.mpr ⟨q, ?_⟩
    have hmem : (Quotient.out q)⁻¹ * g ∈ U₀ := by
      have hq : (QuotientGroup.mk (s := U₀) (Quotient.out q)) = QuotientGroup.mk (s := U₀) g :=
        QuotientGroup.out_eq' q
      exact QuotientGroup.eq.mp hq
    exact ⟨(Quotient.out q)⁻¹ * g, hmem, by simp⟩
  have hopen : ∀ q : G₀ ⧸ U₀, IsOpen ((Quotient.out q * ·) '' (U₀ : Set G₀)) := fun q ↦
    (Homeomorph.mulLeft (Quotient.out q)).isOpen_image.mpr hU₀
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ hopen hcov
  exact ⟨t, ht⟩

private lemma coset_disjoint_of_ne {G₀ : Type*} [Group G₀] (U₀ : Subgroup G₀)
    {q₁ q₂ : G₀ ⧸ U₀} (hne : q₁ ≠ q₂) {u₁ u₂ : U₀} :
    Quotient.out q₁ * (u₁ : G₀) ≠ Quotient.out q₂ * (u₂ : G₀) := by
  intro heq
  apply hne
  have h1 : QuotientGroup.mk (s := U₀) (Quotient.out q₁ * (u₁ : G₀)) = q₁ := by
    rw [← QuotientGroup.out_eq' q₁]
    refine QuotientGroup.eq.mpr ?_
    simp [mul_assoc, U₀.inv_mem u₁.2]
  have h2 : QuotientGroup.mk (s := U₀) (Quotient.out q₂ * (u₂ : G₀)) = q₂ := by
    rw [← QuotientGroup.out_eq' q₂]
    refine QuotientGroup.eq.mpr ?_
    simp [mul_assoc, U₀.inv_mem u₂.2]
  rw [← h1, ← h2, heq]

private lemma cc_cosetSlice_integrable {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [MeasurableSpace G₀] [BorelSpace G₀]
    {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀)) (μ₀ : Measure U₀)
    [IsFiniteMeasureOnCompacts μ₀] (F : C_c(G₀, ℝ)) (q : G₀ ⧸ U₀) :
    Integrable (fun u : U₀ ↦ F (Quotient.out q * (u : G₀))) μ₀ := by
  have hcont : Continuous (fun u : U₀ ↦ F (Quotient.out q * (u : G₀))) :=
    F.continuous.comp ((continuous_const_mul (Quotient.out q)).comp continuous_subtype_val)
  have hcl : IsClosedEmbedding (fun u : U₀ ↦ Quotient.out q * (u : G₀)) :=
    (Homeomorph.mulLeft (Quotient.out q)).isClosedEmbedding.comp
      (openSubgroup_isClosed hU₀).isClosedEmbedding_subtypeVal
  have hsupp : HasCompactSupport (fun u : U₀ ↦ F (Quotient.out q * (u : G₀))) :=
    F.hasCompactSupport.comp_isClosedEmbedding hcl
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma cc_coset_finite_support {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [MeasurableSpace G₀]
    {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀)) (μ₀ : Measure U₀)
    (F : C_c(G₀, ℝ)) :
    (Function.support fun q : G₀ ⧸ U₀ ↦ ∫ u : U₀, F (Quotient.out q * (u : G₀)) ∂μ₀).Finite := by
  obtain ⟨t, ht⟩ := compact_subset_finite_cosets hU₀ F.hasCompactSupport
  refine t.finite_toSet.subset fun q hq ↦ ?_
  by_contra hqt
  have hzero : (fun u : U₀ ↦ F (Quotient.out q * (u : G₀))) = 0 := by
    ext u
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    obtain ⟨q', hq', u', hu', heq⟩ := by
      simpa only [mem_iUnion, mem_image] using ht hmem
    exact coset_disjoint_of_ne U₀ (fun h : q' = q ↦ hqt (h ▸ hq'))
      (u₁ := ⟨u', hu'⟩) (u₂ := u) heq
  exact hq (by simp [hzero])

private lemma summable_of_finite_support' {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f : α → β} (hf : (Function.support f).Finite) : Summable f :=
  summable_of_ne_finset_zero (s := hf.toFinset) fun _ hx ↦
    Function.notMem_support.mp fun h ↦ hx (hf.mem_toFinset.mpr h)

/-- Positive linear functional on `C_c(G₀, ℝ)` obtained by summing a regular measure `μ₀` on an
open subgroup `U₀ ≤ G₀` over all left cosets `G₀ ⧸ U₀`. -/
@[nolint defsWithUnderscore]
def restrictedRegularHaarFunctional {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [MeasurableSpace G₀] [BorelSpace G₀]
    {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀)) (μ₀ : Measure U₀)
    [IsFiniteMeasureOnCompacts μ₀] :
    C_c(G₀, ℝ) →ₚ[ℝ] ℝ where
  toFun F := ∑' q : G₀ ⧸ U₀, ∫ u : U₀, F (Quotient.out q * (u : G₀)) ∂μ₀
  map_add' F₁ F₂ := by
    have hs₁ := summable_of_finite_support' (cc_coset_finite_support hU₀ μ₀ F₁)
    have hs₂ := summable_of_finite_support' (cc_coset_finite_support hU₀ μ₀ F₂)
    rw [← hs₁.tsum_add hs₂]
    refine tsum_congr fun q ↦ ?_
    exact integral_add (cc_cosetSlice_integrable hU₀ μ₀ F₁ q)
      (cc_cosetSlice_integrable hU₀ μ₀ F₂ q)
  map_smul' c F := by
    have hs := summable_of_finite_support' (cc_coset_finite_support hU₀ μ₀ F)
    rw [RingHom.id_apply, smul_eq_mul, ← hs.tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    exact integral_const_mul c _
  monotone' F₁ F₂ hle := by
    have hs₁ := summable_of_finite_support' (cc_coset_finite_support hU₀ μ₀ F₁)
    have hs₂ := summable_of_finite_support' (cc_coset_finite_support hU₀ μ₀ F₂)
    refine Summable.tsum_le_tsum (fun q ↦ ?_) hs₁ hs₂
    exact integral_mono (cc_cosetSlice_integrable hU₀ μ₀ F₁ q)
      (cc_cosetSlice_integrable hU₀ μ₀ F₂ q) fun u ↦ hle _

/-- Regular Haar measure on `G₀` glued from a measure `μ₀` on an open subgroup `U₀ ≤ G₀`. -/
@[expose, nolint defsWithUnderscore]
def restrictedRegularHaar {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀))
    (μ₀ : Measure U₀) [IsFiniteMeasureOnCompacts μ₀] : Measure G₀ :=
  RealRMK.rieszMeasure (restrictedRegularHaarFunctional hU₀ μ₀)

lemma restrictedRegularHaar_def {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀))
    (μ₀ : Measure U₀) [IsFiniteMeasureOnCompacts μ₀] :
    restrictedRegularHaar hU₀ μ₀ = RealRMK.rieszMeasure (restrictedRegularHaarFunctional hU₀ μ₀) :=
  rfl

instance regular_restrictedRegularHaar {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀))
    (μ₀ : Measure U₀) [IsFiniteMeasureOnCompacts μ₀] :
    (restrictedRegularHaar hU₀ μ₀).Regular := by
  rw [restrictedRegularHaar_def]; infer_instance

theorem isHaarMeasure_restrictedRegularHaar {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀))
    (μ₀ : Measure U₀) [IsHaarMeasure μ₀] :
    (restrictedRegularHaar hU₀ μ₀).IsHaarMeasure := by
  have hU₀_cl : IsClosed (U₀ : Set G₀) := openSubgroup_isClosed hU₀
  have _ : LocallyCompactSpace U₀ := hU₀_cl.locallyCompactSpace
  have _ : BorelSpace U₀ := Subtype.borelSpace (fun x : G₀ ↦ x ∈ U₀)
  refine
    { lt_top_of_isCompact := fun K hK ↦ hK.measure_lt_top
      map_mul_left_eq_self := fun g ↦ ?_
      open_pos := fun V hV hVne ↦ ?_ }
  · have : ((restrictedRegularHaar hU₀ μ₀).map (g * ·)).Regular :=
      Regular.map (Homeomorph.mulLeft g)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun F ↦ ?_
    change ∫ x, F.toContinuousMap x ∂((restrictedRegularHaar hU₀ μ₀).map (g * ·)) =
      ∫ x, F x ∂(restrictedRegularHaar hU₀ μ₀)
    rw [integral_map (continuous_const_mul g).aemeasurable F.continuous.aestronglyMeasurable]
    let Fg : C_c(G₀, ℝ) :=
      { toFun := fun x ↦ F (g * x)
        continuous_toFun := F.continuous.comp (continuous_const_mul g)
        hasCompactSupport' := by
          change HasCompactSupport (⇑F ∘ ⇑(Homeomorph.mulLeft g))
          exact F.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g) }
    change ∫ x, Fg x ∂(restrictedRegularHaar hU₀ μ₀) =
      ∫ x, F x ∂(restrictedRegularHaar hU₀ μ₀)
    rw [restrictedRegularHaar_def, RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
    change (∑' q : G₀ ⧸ U₀, ∫ u : U₀, F (g * (Quotient.out q * (u : G₀))) ∂μ₀) =
      ∑' q : G₀ ⧸ U₀, ∫ u : U₀, F (Quotient.out q * (u : G₀)) ∂μ₀
    let e : G₀ ⧸ U₀ ≃ G₀ ⧸ U₀ := MulAction.toPerm g
    nth_rw 2 [← e.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    let q' : G₀ ⧸ U₀ := e q
    have hmem_u₀ : (Quotient.out q')⁻¹ * (g * Quotient.out q) ∈ U₀ := by
      have hq1 : QuotientGroup.mk (g * Quotient.out q) = q' := by
        dsimp only [q', e, MulAction.toPerm_apply]
        change g • QuotientGroup.mk (Quotient.out q) = g • q
        rw [QuotientGroup.out_eq']
      have hq2 : QuotientGroup.mk (s := U₀) (Quotient.out q') =
          QuotientGroup.mk (s := U₀) (g * Quotient.out q) := by
        rw [hq1, QuotientGroup.out_eq']
      exact QuotientGroup.leftRel_apply.mp (Quotient.exact' hq2)
    let u₀ : U₀ := ⟨(Quotient.out q')⁻¹ * (g * Quotient.out q), hmem_u₀⟩
    have hmul : ∀ u : U₀, g * (Quotient.out q * (u : G₀)) =
        Quotient.out q' * ((u₀ * u : U₀) : G₀) := fun u ↦ by
      rw [Subgroup.coe_mul]
      dsimp only [u₀]
      group
    have h_fn : (fun u : U₀ ↦ F (g * (Quotient.out q * (u : G₀)))) =
        fun u ↦ F (Quotient.out q' * ((u₀ * u : U₀) : G₀)) :=
      funext fun u ↦ congrArg F (hmul u)
    rw [h_fn]
    exact MeasureTheory.integral_mul_left_eq_self
      (fun u : U₀ ↦ F (Quotient.out q' * (u : G₀))) u₀
  · obtain ⟨x₀, hx₀⟩ := hVne
    obtain ⟨F, hF1, hF_supp, hF_sub, hF_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hV
        (singleton_subset_iff.mpr hx₀)
    let Fc : C_c(G₀, ℝ) := ⟨F, hF_supp⟩
    let q₀ : G₀ ⧸ U₀ := QuotientGroup.mk x₀
    have hu₀ : (Quotient.out q₀)⁻¹ * x₀ ∈ U₀ := by
      have hq : QuotientGroup.mk (Quotient.out q₀) = QuotientGroup.mk x₀ :=
        QuotientGroup.out_eq' q₀
      exact QuotientGroup.leftRel_apply.mp (Quotient.exact' hq)
    let u₀ : U₀ := ⟨(Quotient.out q₀)⁻¹ * x₀, hu₀⟩
    have hcl : IsClosedEmbedding (fun u : U₀ ↦ Quotient.out q₀ * (u : G₀)) :=
      (Homeomorph.mulLeft (Quotient.out q₀)).isClosedEmbedding.comp
        hU₀_cl.isClosedEmbedding_subtypeVal
    have hsupp_slice : HasCompactSupport (fun u : U₀ ↦ Fc (Quotient.out q₀ * (u : G₀))) :=
      Fc.hasCompactSupport.comp_isClosedEmbedding hcl
    have hpos_slice : 0 < ∫ u : U₀, Fc (Quotient.out q₀ * (u : G₀)) ∂μ₀ :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (Fc.continuous.comp ((continuous_const_mul _).comp continuous_subtype_val))
        hsupp_slice (fun u ↦ (hF_Icc _).1) (x := u₀) (by
          have hx_eq : Quotient.out q₀ * (u₀ : G₀) = x₀ := by simp [u₀]
          have h1 : Fc x₀ = 1 := hF1 (mem_singleton x₀)
          simp [Fc, hx_eq, h1])
    have hs := summable_of_finite_support' (cc_coset_finite_support hU₀ μ₀ Fc)
    have hnonneg : ∀ q : G₀ ⧸ U₀, 0 ≤ ∫ u : U₀, Fc (Quotient.out q * (u : G₀)) ∂μ₀ := fun q ↦
      integral_nonneg fun u ↦ (hF_Icc _).1
    have hpos_tot : 0 < restrictedRegularHaarFunctional hU₀ μ₀ Fc :=
      hpos_slice.trans_le (hs.le_tsum q₀ fun q _ ↦ hnonneg q)
    have hsub_fc : tsupport ⇑Fc ⊆ V := hF_sub
    have hle := RealRMK.le_rieszMeasure_tsupport_subset
      (restrictedRegularHaarFunctional hU₀ μ₀) (f := Fc)
      (fun g ↦ mem_Icc.mp (hF_Icc g)) hsub_fc
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos_tot) hle).ne'

theorem restrictedRegularHaar_comap_subgroup {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]
    [IsTopologicalGroup G₀] [LocallyCompactSpace G₀] [T2Space G₀]
    [MeasurableSpace G₀] [BorelSpace G₀] {U₀ : Subgroup G₀} (hU₀ : IsOpen (U₀ : Set G₀))
    (μ₀ : Measure U₀) [IsHaarMeasure μ₀] [μ₀.Regular] :
    (restrictedRegularHaar hU₀ μ₀).comap U₀.subtype = μ₀ := by
  classical
  have hU₀_cl : IsClosed (U₀ : Set G₀) := openSubgroup_isClosed hU₀
  have _ : LocallyCompactSpace U₀ := hU₀_cl.locallyCompactSpace
  have _ : BorelSpace U₀ := Subtype.borelSpace (fun x : G₀ ↦ x ∈ U₀)
  have _ : (restrictedRegularHaar hU₀ μ₀).IsHaarMeasure :=
    isHaarMeasure_restrictedRegularHaar hU₀ μ₀
  have hemb : Topology.IsOpenEmbedding (U₀.subtype : U₀ → G₀) :=
    hU₀.isOpenEmbedding_subtypeVal
  have _ : ((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype).Regular :=
    Regular.comap' (restrictedRegularHaar hU₀ μ₀) hemb
  have _ : ((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype).IsHaarMeasure := by
    have hm : MeasurableEmbedding (U₀.subtype : U₀ → G₀) := hemb.measurableEmbedding
    have _ : IsFiniteMeasureOnCompacts ((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype) :=
      ⟨fun K hK ↦ hm.comap_apply _ K ▸ (hK.image hemb.continuous).measure_lt_top⟩
    have _ : IsOpenPosMeasure ((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype) :=
      ⟨fun U hU hUne ↦ hm.comap_apply _ U ▸
        ((hemb.isOpenMap U hU).measure_pos _ (hUne.image _)).ne'⟩
    have _ : IsMulLeftInvariant ((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype) := by
      refine ⟨fun h ↦ Measure.ext fun A hA ↦ ?_⟩
      rw [Measure.map_apply (measurable_const_mul h) hA, hm.comap_apply, hm.comap_apply]
      have himg : (U₀.subtype : U₀ → G₀) '' ((fun x : U₀ ↦ h * x) ⁻¹' A) =
          (fun y : G₀ ↦ (h : G₀) * y) ⁻¹' ((U₀.subtype : U₀ → G₀) '' A) := by
        ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨h * x, hx, map_mul U₀.subtype h x⟩, ?_⟩
        rintro ⟨x, hx, hy⟩
        have hy_mem : y ∈ U₀ := by
          have h_eq : (h : G₀)⁻¹ * ((h : G₀) * y) = (h : G₀)⁻¹ * (x : G₀) :=
            congrArg ((h : G₀)⁻¹ * ·) hy.symm
          rw [inv_mul_cancel_left] at h_eq
          rw [h_eq]
          exact U₀.mul_mem (U₀.inv_mem h.2) x.2
        exact ⟨⟨y, hy_mem⟩, by
          change h * ⟨y, hy_mem⟩ ∈ A
          have hxy : h * ⟨y, hy_mem⟩ = x := Subtype.ext hy.symm
          simpa [hxy] using hx, rfl⟩
      rw [himg, measure_preimage_mul]
    exact ⟨⟩
  obtain ⟨φ, hφ_supp, hφ_nn, hφ_pos⟩ := exists_continuous_nonneg_pos (1 : U₀)
  have heq : (restrictedRegularHaar hU₀ μ₀).comap U₀.subtype =
      Measure.haarScalarFactor ((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype) μ₀ • μ₀ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular _ μ₀
  suffices hsf :
      Measure.haarScalarFactor ((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype) μ₀ = 1 by
    rw [heq, hsf, one_smul]
  rw [← NNReal.coe_inj, NNReal.coe_one,
    Measure.haarScalarFactor_eq_integral_div_of_continuous_nonneg_pos _ μ₀
      ⟨hφ_supp, hφ_nn, hφ_pos⟩]
  have hint_pos : ∫ u, φ u ∂μ₀ ≠ 0 :=
    (φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφ_supp hφ_nn hφ_pos).ne'
  rw [div_eq_one_iff_eq hint_pos]
  let φ_ext : G₀ → ℝ := fun g ↦ if hg : g ∈ U₀ then φ ⟨g, hg⟩ else 0
  have hcont_ext : Continuous φ_ext := by
    rw [continuous_iff_continuousAt]
    intro g
    by_cases hg : g ∈ U₀
    · have hsub : ContinuousAt (fun u : U₀ ↦ φ u) ⟨g, hg⟩ := φ.continuous.continuousAt
      have ht : Tendsto (fun x : G₀ ↦ φ_ext x) (𝓝 g) (𝓝 (φ ⟨g, hg⟩)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h_u : ∀ᶠ u : U₀ in Filter.comap Subtype.val (𝓝 g),
            dist (φ u) (φ ⟨g, hg⟩) < ε := by
          rw [← nhds_subtype_eq_comap]
          exact Metric.tendsto_nhds.mp hsub ε hε
        filter_upwards [hU₀.mem_nhds hg, Filter.eventually_comap.mp h_u] with x hxU ht
        have h_eq : φ_ext x = φ ⟨x, hxU⟩ := by
          dsimp only [φ_ext]
          split_ifs with h
          · rfl
          · exact (h hxU).elim
        rw [h_eq]
        exact ht ⟨x, hxU⟩ rfl
      simpa [ContinuousAt, φ_ext, hg] using ht
    · have hU₀c_nhds : (U₀ : Set G₀)ᶜ ∈ 𝓝 g := hU₀_cl.isOpen_compl.mem_nhds hg
      have hzero : φ_ext =ᶠ[𝓝 g] 0 := by
        filter_upwards [hU₀c_nhds] with x hx
        have hx' : x ∉ U₀ := hx
        simp [φ_ext, hx']
      simpa [ContinuousAt, φ_ext, hg] using continuousAt_const.congr hzero.symm
  have hsupp_ext : HasCompactSupport φ_ext := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hφ_supp.image continuous_subtype_val) fun g hg ↦ ?_
    by_cases hmem : g ∈ U₀
    · refine ⟨⟨g, hmem⟩, subset_tsupport _ ?_, rfl⟩
      intro h0
      exact hg (by simp [φ_ext, hmem, h0])
    · exact False.elim (hg (by simp [φ_ext, hmem]))
  let Φ : C_c(G₀, ℝ) := ⟨⟨φ_ext, hcont_ext⟩, hsupp_ext⟩
  have h_lhs : ∫ u, φ u ∂((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype) =
      ∫ g, Φ g ∂(restrictedRegularHaar hU₀ μ₀) := by
    have hmap : Measure.map U₀.subtype ((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype) =
        (restrictedRegularHaar hU₀ μ₀).restrict (U₀ : Set G₀) := by
      rw [hemb.measurableEmbedding.map_comap, Subgroup.coe_subtype, Subtype.range_coe]
    have hΦ_meas : StronglyMeasurable (Φ : G₀ → ℝ) := Φ.continuous.stronglyMeasurable
    have h_res : ∫ u, φ u ∂((restrictedRegularHaar hU₀ μ₀).comap U₀.subtype) =
        ∫ g in (U₀ : Set G₀), Φ g ∂(restrictedRegularHaar hU₀ μ₀) := by
      rw [← hmap,
        integral_map hemb.measurableEmbedding.measurable.aemeasurable hΦ_meas.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      simp [Φ, φ_ext, u.2]
    rw [h_res, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro g hg
    have hg' : g ∉ U₀ := hg
    simp [Φ, φ_ext, hg']
  have h_rhs : ∫ g, Φ g ∂(restrictedRegularHaar hU₀ μ₀) = ∫ u, φ u ∂μ₀ := by
    rw [restrictedRegularHaar_def, RealRMK.integral_rieszMeasure]
    change (∑' q : G₀ ⧸ U₀, ∫ u : U₀, Φ (Quotient.out q * (u : G₀)) ∂μ₀) = ∫ u, φ u ∂μ₀
    let q₁ : G₀ ⧸ U₀ := QuotientGroup.mk (1 : G₀)
    have h_only_one : ∀ q : G₀ ⧸ U₀, q ≠ q₁ →
        ∫ u : U₀, Φ (Quotient.out q * (u : G₀)) ∂μ₀ = 0 := fun q hq ↦ by
      have hzero : ∀ u : U₀, Φ (Quotient.out q * (u : G₀)) = 0 := fun u ↦ by
        have hnot : Quotient.out q * (u : G₀) ∉ U₀ := by
          intro hmem
          apply hq
          have h1 : QuotientGroup.mk (s := U₀) (Quotient.out q * (u : G₀)) = q₁ := by
            refine QuotientGroup.eq.mpr ?_
            simpa using U₀.inv_mem hmem
          have h2 : QuotientGroup.mk (s := U₀) (Quotient.out q * (u : G₀)) = q := by
            rw [← QuotientGroup.out_eq' q]
            refine QuotientGroup.eq.mpr ?_
            simp [mul_assoc, U₀.inv_mem u.2]
          exact h2.symm.trans h1
        simp [Φ, φ_ext, hnot]
      simp [hzero]
    rw [tsum_eq_single q₁ h_only_one]
    have hout1 : Quotient.out q₁ ∈ U₀ := by
      have hq : QuotientGroup.mk (s := U₀) (Quotient.out q₁) = QuotientGroup.mk (1 : G₀) :=
        QuotientGroup.out_eq' q₁
      exact U₀.inv_mem_iff.mp (by simpa using QuotientGroup.eq.mp hq)
    let u₁ : U₀ := ⟨Quotient.out q₁, hout1⟩
    have hslice : (fun u : U₀ ↦ Φ (Quotient.out q₁ * (u : G₀))) = fun u ↦ φ (u₁ * u) := by
      ext u
      have hmul_mem : Quotient.out q₁ * (u : G₀) ∈ U₀ := U₀.mul_mem hout1 u.2
      change (if hg : Quotient.out q₁ * (u : G₀) ∈ U₀ then
        φ ⟨Quotient.out q₁ * (u : G₀), hg⟩ else 0) = φ (u₁ * u)
      split_ifs
      rfl
    rw [hslice]
    exact MeasureTheory.integral_mul_left_eq_self (fun u ↦ φ u) u₁
  rw [h_lhs, h_rhs]

theorem isCompact_subset_directed_iUnion_of_isOpen {X ι : Type*} [TopologicalSpace X]
    {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_dir : Directed (· ⊆ ·) U)
    (hU_cov : ⋃ i, U i = Set.univ) [Nonempty ι] {K : Set X} (hK : IsCompact K) :
    ∃ i₀ : ι, K ⊆ U i₀ := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open (fun x _ ↦ hU_cov ▸ mem_univ x)
  have hfin : ∀ s : Finset ι, ∃ i₀ : ι, ∀ i ∈ s, U i ⊆ U i₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert a s _ ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hac, hbc⟩ := hU_dir a b
      exact ⟨c, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hac
        · exact (hb i his).trans hbc⟩
  obtain ⟨i₀, hi₀⟩ := hfin t
  exact ⟨i₀, ht.trans (iUnion₂_subset fun i hi ↦ hi₀ i hi)⟩

private lemma lintegral_finset_sum_ennreal {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : Finset ι) (g : ι → X → ℝ≥0∞) (hg : ∀ k ∈ T, Measurable (g k)) :
    ∫⁻ x, (∑ k ∈ T, g k x) ∂μ = ∑ k ∈ T, ∫⁻ x, g k x ∂μ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hg a (Finset.mem_insert_self a s)),
      ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)]

theorem tendsto_integral_monotone_open_of_regular {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [SemilatticeSup ι] [Nonempty ι]
    {μ : Measure X} [μ.Regular] {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hU_mono : Monotone U) (hU_cov : ⋃ i, U i = Set.univ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Integrable f μ) :
    Tendsto (fun i : ι ↦ ∫ x in U i, f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ≥0∞ := ENNReal.ofReal (ε / 2)
  let δ₂ : ℝ≥0∞ := ENNReal.ofReal (ε / 4)
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos hε)
  have hδ₂_pos : 0 < δ₂ := ENNReal.ofReal_pos.mpr (by positivity)
  have h_fin : ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤ := hf.hasFiniteIntegral
  by_cases hL0 : ∫⁻ x, ‖f x‖ₑ ∂μ = 0
  · refine Filter.Eventually.of_forall fun i ↦ ?_
    have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 :=
      (lintegral_eq_zero_iff' hf.aestronglyMeasurable.eNorm).mp hL0
    have hzero : ∀ᵐ x ∂μ, f x = 0 := hae.mono fun x hx ↦ by simpa using hx
    have h1 : ∫ x in U i, f x ∂μ = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae hzero)
    have h2 : ∫ x, f x ∂μ = 0 := integral_eq_zero_of_ae hzero
    simpa [h1, h2] using hε
  · have h_sup : ∫⁻ x, ‖f x‖ₑ ∂μ - δ₂ <
        ⨆ (φ : SimpleFunc X ℝ≥0) (_ : ∀ x, (φ x : ℝ≥0∞) ≤ ‖f x‖ₑ),
          (φ.map ENNReal.ofNNReal).lintegral μ := by
      rw [← MeasureTheory.lintegral_eq_nnreal]
      exact ENNReal.sub_lt_self h_fin.ne hL0 hδ₂_pos.ne'
    obtain ⟨φ, hφ_gt⟩ := lt_iSup_iff.mp h_sup
    obtain ⟨hφ_le, hφ_lt⟩ := lt_iSup_iff.mp hφ_gt
    let S_vals := φ.range.erase 0
    have hK_ex : ∀ y : ℝ≥0, y ∈ S_vals → ∃ K ⊆ φ ⁻¹' {y}, IsCompact K ∧
        μ (φ ⁻¹' {y}) < μ K + δ / ((y : ℝ≥0∞) * (S_vals.card + 1)) := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have hy_pos : (0 : ℝ≥0∞) < y := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy0)
      have h_meas_lt : μ (φ ⁻¹' {y}) < ⊤ := by
        have h_mul_le : (y : ℝ≥0∞) * μ (φ ⁻¹' {y}) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
          calc (y : ℝ≥0∞) * μ (φ ⁻¹' {y})
              = ∫⁻ _ in φ ⁻¹' {y}, (y : ℝ≥0∞) ∂μ := (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ x in φ ⁻¹' {y}, ‖f x‖ₑ ∂μ := by
                refine setLIntegral_mono_ae hf.aestronglyMeasurable.eNorm.restrict
                  (.of_forall fun x hx ↦ ?_)
                rw [mem_preimage, mem_singleton_iff] at hx
                simpa [hx] using hφ_le x
            _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
        rcases eq_or_ne (μ (φ ⁻¹' {y})) ⊤ with ht | hn
        · rw [ht, ENNReal.mul_top hy_pos.ne'] at h_mul_le
          exact False.elim (h_fin.not_ge h_mul_le)
        · exact lt_top_iff_ne_top.mpr hn
      have herr_pos : δ / ((y : ℝ≥0∞) * (S_vals.card + 1)) ≠ 0 := by
        refine ENNReal.div_ne_zero.mpr ⟨hδ_pos.ne', ?_⟩
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
      exact (φ.measurableSet_preimage {y}).exists_isCompact_lt_add h_meas_lt.ne herr_pos
    choose K hK_sub hK_comp hK_lt using hK_ex
    let K_tot : Set X := ⋃ (y ∈ S_vals) (hy : y ∈ S_vals), K y hy
    have hK_tot_eq : K_tot = ⋃ p : {y : ℝ≥0 // y ∈ S_vals}, K p.1 p.2 := by
      ext x; simp [K_tot]
    have hK_tot_comp : IsCompact K_tot := by
      rw [hK_tot_eq]
      have _ : Finite {y : ℝ≥0 // y ∈ S_vals} := S_vals.finite_toSet.to_subtype
      exact isCompact_iUnion fun p ↦ hK_comp p.1 p.2
    obtain ⟨i₀, hi₀⟩ := isCompact_subset_directed_iUnion_of_isOpen hU_open
      (hU_mono.directed_le) hU_cov hK_tot_comp
    rw [Filter.eventually_atTop]
    refine ⟨i₀, fun i hi ↦ ?_⟩
    have hUi_sub : K_tot ⊆ U i := hi₀.trans (hU_mono hi)
    have hUm : MeasurableSet (U i) := (hU_open i).measurableSet
    have hcompl_lt : ∫⁻ x in (U i)ᶜ, (φ x : ℝ≥0∞) ∂μ ≤ δ := by
      have h_eq : (∫⁻ x in (U i)ᶜ, (φ x : ℝ≥0∞) ∂μ) =
          ∑ y ∈ S_vals, (y : ℝ≥0∞) * μ ((φ ⁻¹' {y}) ∩ (U i)ᶜ) := by
        have h_ind : ∀ x, ((U i)ᶜ.indicator (fun x ↦ (φ x : ℝ≥0∞)) x) =
            ∑ y ∈ S_vals, ((y : ℝ≥0∞) * ((φ ⁻¹' {y} ∩ (U i)ᶜ).indicator (fun _ ↦ 1) x)) := by
          intro x
          by_cases hxu : x ∈ (U i)ᶜ
          · rw [Set.indicator_of_mem hxu]
            by_cases hφ0 : φ x = 0
            · rw [hφ0, ENNReal.coe_zero]
              refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
              have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
              have hnot : x ∉ φ ⁻¹' {y} ∩ (U i)ᶜ := fun h ↦ hy0 (by
                have h1 : φ x = y := h.1
                rw [hφ0] at h1
                exact h1.symm)
              rw [Set.indicator_of_notMem hnot, mul_zero]
            · have hxS : φ x ∈ S_vals := Finset.mem_erase.mpr ⟨hφ0, φ.mem_range_self x⟩
              rw [Finset.sum_eq_single (φ x)]
              · have hmem : x ∈ φ ⁻¹' {φ x} ∩ (U i)ᶜ := ⟨rfl, hxu⟩
                rw [Set.indicator_of_mem hmem, mul_one]
              · intro y _ hy_ne
                have hnot : x ∉ φ ⁻¹' {y} ∩ (U i)ᶜ := fun h ↦ hy_ne (by exact h.1.symm)
                rw [Set.indicator_of_notMem hnot, mul_zero]
              · intro hnot; exact (hnot hxS).elim
          · rw [Set.indicator_of_notMem hxu]
            refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
            have hnot : x ∉ φ ⁻¹' {y} ∩ (U i)ᶜ := fun h ↦ hxu h.2
            rw [Set.indicator_of_notMem hnot, mul_zero]
        rw [← lintegral_indicator hUm.compl]
        simp_rw [h_ind]
        rw [lintegral_finset_sum_ennreal μ S_vals _ fun y _ ↦ (Measurable.const_mul
          (measurable_const.indicator ((φ.measurableSet_preimage {y}).inter hUm.compl)) _)]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [lintegral_const_mul _ (measurable_const.indicator
          ((φ.measurableSet_preimage {y}).inter hUm.compl)),
          lintegral_indicator ((φ.measurableSet_preimage {y}).inter hUm.compl),
          setLIntegral_const, one_mul]
      rw [h_eq]
      have h_term : ∀ y ∈ S_vals,
          (y : ℝ≥0∞) * μ ((φ ⁻¹' {y}) ∩ (U i)ᶜ) ≤ δ / (S_vals.card + 1) := by
        intro y hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        have hy_pos : (0 : ℝ≥0∞) < y := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy0)
        have hK_sub_Ui : K y hy ⊆ U i :=
          (subset_iUnion (fun hy' : y ∈ S_vals ↦ K y hy') hy).trans
            ((subset_biUnion_of_mem (u := fun y ↦ ⋃ (hy' : y ∈ S_vals), K y hy') hy).trans hUi_sub)
        have hdiff_sub : (φ ⁻¹' {y}) ∩ (U i)ᶜ ⊆ φ ⁻¹' {y} \ K y hy := fun x ⟨hx1, hx2⟩ ↦
          ⟨hx1, fun hxK ↦ hx2 (hK_sub_Ui hxK)⟩
        have hdiff_lt : μ (φ ⁻¹' {y} \ K y hy) ≤ δ / ((y : ℝ≥0∞) * (S_vals.card + 1)) := by
          have hKm := (hK_comp y hy).isClosed.measurableSet
          have hK_ne : μ (K y hy) ≠ ⊤ := (hK_comp y hy).measure_lt_top.ne
          rw [measure_sdiff (hK_sub y hy) hKm.nullMeasurableSet hK_ne]
          exact tsub_le_iff_right.mpr (by rw [add_comm]; exact (hK_lt y hy).le)
        calc (y : ℝ≥0∞) * μ ((φ ⁻¹' {y}) ∩ (U i)ᶜ)
            ≤ (y : ℝ≥0∞) * μ (φ ⁻¹' {y} \ K y hy) := by gcongr
          _ ≤ (y : ℝ≥0∞) * (δ / ((y : ℝ≥0∞) * (S_vals.card + 1))) := by gcongr
          _ = (y : ℝ≥0∞) * δ / ((y : ℝ≥0∞) * (S_vals.card + 1)) := by
              rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
          _ = δ / (S_vals.card + 1) := by
              rw [ENNReal.div_eq_inv_mul,
                ENNReal.mul_inv (Or.inl hy_pos.ne') (Or.inl ENNReal.coe_ne_top)]
              calc (y : ℝ≥0∞)⁻¹ * (S_vals.card + 1 : ℝ≥0∞)⁻¹ * ((y : ℝ≥0∞) * δ)
                  = ((y : ℝ≥0∞) * (y : ℝ≥0∞)⁻¹) * ((S_vals.card + 1 : ℝ≥0∞)⁻¹ * δ) := by ring
                _ = 1 * (δ / (S_vals.card + 1)) := by
                    rw [ENNReal.mul_inv_cancel hy_pos.ne' ENNReal.coe_ne_top,
                      ENNReal.div_eq_inv_mul]
                _ = δ / (S_vals.card + 1) := one_mul _
      calc ∑ y ∈ S_vals, (y : ℝ≥0∞) * μ ((φ ⁻¹' {y}) ∩ (U i)ᶜ)
          ≤ ∑ _y ∈ S_vals, δ / (S_vals.card + 1) := Finset.sum_le_sum h_term
        _ = S_vals.card * (δ / (S_vals.card + 1)) := by simp
        _ ≤ δ := by
            rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
            exact ENNReal.div_le_of_le_mul (by
              have hle : (S_vals.card : ℝ≥0∞) ≤ S_vals.card + 1 := le_self_add
              simpa [mul_comm] using mul_le_mul_of_nonneg_right hle (bot_le : (0 : ℝ≥0∞) ≤ δ))
    have hf_compl_lt : ∫⁻ x in (U i)ᶜ, ‖f x‖ₑ ∂μ < ENNReal.ofReal ε := by
      have hsplit_f : ∫⁻ x, ‖f x‖ₑ ∂μ =
          ∫⁻ x in U i, ‖f x‖ₑ ∂μ + ∫⁻ x in (U i)ᶜ, ‖f x‖ₑ ∂μ := by
        rw [← lintegral_indicator hUm, ← lintegral_indicator hUm.compl, ← lintegral_add_left'
          (hf.aestronglyMeasurable.eNorm.indicator hUm)]
        refine lintegral_congr fun x ↦ ?_
        by_cases h : x ∈ U i <;> simp [h]
      have hsplit_phi : (φ.map ENNReal.ofNNReal).lintegral μ =
          ∫⁻ x in U i, (φ x : ℝ≥0∞) ∂μ + ∫⁻ x in (U i)ᶜ, (φ x : ℝ≥0∞) ∂μ := by
        have hm : Measurable (fun x ↦ (φ x : ℝ≥0∞)) := (φ.map ENNReal.ofNNReal).measurable
        rw [← SimpleFunc.lintegral_eq_lintegral, ← lintegral_indicator hUm,
          ← lintegral_indicator hUm.compl, ← lintegral_add_left (hm.indicator hUm)]
        refine lintegral_congr fun x ↦ ?_
        by_cases h : x ∈ U i <;> simp [h]
      have hU_le : ∫⁻ x in U i, (φ x : ℝ≥0∞) ∂μ ≤ ∫⁻ x in U i, ‖f x‖ₑ ∂μ :=
        setLIntegral_mono' hUm fun x _ ↦ hφ_le x
      have hU_fin : ∫⁻ x in U i, (φ x : ℝ≥0∞) ∂μ ≠ ⊤ :=
        (hU_le.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt h_fin)).ne
      have h_diff_le : ∫⁻ x in (U i)ᶜ, ‖f x‖ₑ ∂μ ≤ ∫⁻ x in (U i)ᶜ, (φ x : ℝ≥0∞) ∂μ + δ₂ := by
        rw [← ENNReal.add_le_add_iff_left hU_fin]
        calc ∫⁻ x in U i, (φ x : ℝ≥0∞) ∂μ + ∫⁻ x in (U i)ᶜ, ‖f x‖ₑ ∂μ
            ≤ ∫⁻ x in U i, ‖f x‖ₑ ∂μ + ∫⁻ x in (U i)ᶜ, ‖f x‖ₑ ∂μ := by gcongr
          _ = ∫⁻ x, ‖f x‖ₑ ∂μ := hsplit_f.symm
          _ ≤ (φ.map ENNReal.ofNNReal).lintegral μ + δ₂ := tsub_le_iff_right.mp hφ_lt.le
          _ = ∫⁻ x in U i, (φ x : ℝ≥0∞) ∂μ + (∫⁻ x in (U i)ᶜ, (φ x : ℝ≥0∞) ∂μ + δ₂) := by
              rw [hsplit_phi, add_assoc]
      have hδ₂_lt : δ₂ < δ := ENNReal.ofReal_lt_ofReal_iff (half_pos hε) |>.mpr (by linarith)
      have hε_eq : δ + δ = ENNReal.ofReal ε := by
        dsimp only [δ]
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
      calc ∫⁻ x in (U i)ᶜ, ‖f x‖ₑ ∂μ
          ≤ ∫⁻ x in (U i)ᶜ, (φ x : ℝ≥0∞) ∂μ + δ₂ := h_diff_le
        _ ≤ δ + δ₂ := by gcongr
        _ < δ + δ := ENNReal.add_lt_add_left ENNReal.ofReal_lt_top.ne hδ₂_lt
        _ = ENNReal.ofReal ε := hε_eq
    have hsub_eq : (∫ x in U i, f x ∂μ) - ∫ x, f x ∂μ = - ∫ x in (U i)ᶜ, f x ∂μ := by
      rw [← integral_add_compl hUm hf]
      abel
    rw [dist_eq_norm, hsub_eq, norm_neg]
    calc ‖∫ x in (U i)ᶜ, f x ∂μ‖
        ≤ ∫ x in (U i)ᶜ, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
      _ = (∫⁻ x in (U i)ᶜ, ‖f x‖ₑ ∂μ).toReal := by
          have h_eq_l : ∫⁻ x in (U i)ᶜ, ENNReal.ofReal ‖f x‖ ∂μ =
              ∫⁻ x in (U i)ᶜ, ‖f x‖ₑ ∂μ := lintegral_congr fun x ↦ ofReal_norm (f x)
          rw [← h_eq_l, ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn.norm
            (.of_forall fun _ ↦ norm_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      _ < (ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_strict_mono ENNReal.ofReal_lt_top.ne hf_compl_lt
      _ = ε := ENNReal.toReal_ofReal hε.le

theorem lintegral_eq_iSup_monotone_open_of_continuous_of_regular {X ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SemilatticeSup ι]
    [Nonempty ι] {μ : Measure X} [μ.Regular] {U : ι → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hU_mono : Monotone U) (hU_cov : ⋃ i, U i = Set.univ)
    {f : X → ℝ≥0∞} (hf : Continuous f) :
    ∫⁻ x, f x ∂μ = ⨆ i : ι, ∫⁻ x in U i, f x ∂μ := by
  refine le_antisymm ?_ (iSup_le fun i ↦ setLIntegral_le_lintegral _ _)
  let s (n : ℕ) (x : X) : ℝ≥0∞ :=
    ∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
      (1 / (2 ^ n : ℝ≥0∞)) * {x : X | ((k : ℝ≥0∞) / 2 ^ n) < f x}.indicator (fun _ ↦ 1) x
  have hs_meas (n : ℕ) : Measurable (s n) := by
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.const_mul ?_ _
    refine measurable_const.indicator (isOpen_lt continuous_const hf).measurableSet
  have h_open_eq : ∀ V : Set X, IsOpen V → μ V = ⨆ i : ι, μ (V ∩ U i) := fun V hV ↦ by
    refine le_antisymm ?_ (iSup_le fun i ↦ measure_mono inter_subset_left)
    rw [hV.measure_eq_iSup_isCompact]
    refine iSup_le fun K ↦ iSup_le fun hKV ↦ iSup_le fun hKc ↦ ?_
    obtain ⟨i₀, hi₀⟩ := isCompact_subset_directed_iUnion_of_isOpen hU_open hU_mono.directed_le
      hU_cov hKc
    exact le_iSup_of_le i₀ (measure_mono (subset_inter hKV hi₀))
  have hs_le_sup (n : ℕ) : ∫⁻ x, s n x ∂μ ≤ ⨆ i : ι, ∫⁻ x in U i, f x ∂μ := by
    let V (k : ℕ) : Set X := {x : X | ((k : ℝ≥0∞) / 2 ^ n) < f x}
    have hV_open (k : ℕ) : IsOpen (V k) := isOpen_lt continuous_const hf
    have hs_eval : ∫⁻ x, s n x ∂μ =
        ∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1), (1 / (2 ^ n : ℝ≥0∞)) * μ (V k) := by
      dsimp only [s]
      rw [lintegral_finset_sum_ennreal μ _ _ fun k _ ↦
        (measurable_const.indicator (hV_open k).measurableSet).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lintegral_const_mul _ (measurable_const.indicator (hV_open k).measurableSet),
        lintegral_indicator (hV_open k).measurableSet, setLIntegral_const, one_mul]
    have hs_res (i : ι) : ∫⁻ x in U i, s n x ∂μ =
        ∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1), (1 / (2 ^ n : ℝ≥0∞)) * μ (V k ∩ U i) := by
      dsimp only [s]
      rw [lintegral_finset_sum_ennreal (μ.restrict (U i)) _ _ fun k _ ↦
        (measurable_const.indicator (hV_open k).measurableSet).const_mul _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [lintegral_const_mul _ (Measurable.indicator measurable_const (hV_open k).measurableSet),
        ← lintegral_indicator (hU_open i).measurableSet]
      have h_ind_eq : (U i).indicator ((V k).indicator (fun _ ↦ (1 : ℝ≥0∞))) =
          (V k ∩ U i).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; by_cases h1 : x ∈ V k <;> by_cases h2 : x ∈ U i <;> simp [h1, h2]
      change (1 / (2 ^ n : ℝ≥0∞)) * ∫⁻ x, (U i).indicator ((V k).indicator (fun _ ↦ 1)) x ∂μ = _
      rw [h_ind_eq, lintegral_indicator ((hV_open k).inter (hU_open i)).measurableSet,
        setLIntegral_const, one_mul]
    have hs_le_f (x : X) : s n x ≤ f x := by
      dsimp only [s]
      simp only [Set.indicator_apply]
      let t : Finset ℕ := (Finset.Ico 1 (n * 2 ^ n + 1)).filter fun k ↦
        ((k : ℝ≥0∞) / 2 ^ n) < f x
      have h_eq : (∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
          (1 / (2 ^ n : ℝ≥0∞)) * (if x ∈ {x : X | ((k : ℝ≥0∞) / 2 ^ n) < f x} then 1 else 0)) =
          (t.card : ℝ≥0∞) / 2 ^ n := by
        simp_rw [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
        have hflt : (∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
            if ((k : ℝ≥0∞) / 2 ^ n) < f x then (1 / (2 ^ n : ℝ≥0∞)) else 0) =
            ∑ _k ∈ t, (1 / (2 ^ n : ℝ≥0∞)) := (Finset.sum_filter _ _).symm
        rw [hflt, Finset.sum_const, nsmul_eq_mul, one_div, ← div_eq_mul_inv]
      rw [h_eq]
      rcases t.eq_empty_or_nonempty with h_emp | h_ne
      · simp [h_emp]
      · obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := t.exists_max_image id h_ne
        have hk₀_lt : ((k₀ : ℝ≥0∞) / 2 ^ n) < f x := (Finset.mem_filter.mp hk₀_mem).2
        have h_card : t.card ≤ k₀ := by
          have hsub : t ⊆ Finset.Icc 1 k₀ := fun k hk ↦ Finset.mem_Icc.mpr
            ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1, hk₀_max k hk⟩
          calc t.card ≤ (Finset.Icc 1 k₀).card := Finset.card_le_card hsub
            _ = k₀ := by simp
        calc (t.card : ℝ≥0∞) / 2 ^ n
            ≤ (k₀ : ℝ≥0∞) / 2 ^ n := by gcongr
          _ ≤ f x := hk₀_lt.le
    rw [hs_eval]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let T := Finset.Ico 1 (n * 2 ^ n + 1)
    by_cases h_inf : ∃ k ∈ T, μ (V k) = ⊤
    · obtain ⟨k, hkT, hktop⟩ := h_inf
      have h_sup_top : ⨆ i : ι, μ (V k ∩ U i) = ⊤ := (h_open_eq (V k) (hV_open k)).symm.trans hktop
      have hc_pos : (0 : ℝ≥0∞) < 1 / (2 ^ n : ℝ≥0∞) :=
        ENNReal.div_pos one_ne_zero (ENNReal.pow_ne_top (by norm_num))
      have h_iSup_mul : ⨆ i : ι, (1 / (2 ^ n : ℝ≥0∞)) * μ (V k ∩ U i) = ⊤ := by
        rw [← ENNReal.mul_iSup, h_sup_top, ENNReal.mul_top hc_pos.ne']
      have h_rhs_top : ⨆ i : ι, ∫⁻ x in U i, f x ∂μ = ⊤ := by
        refine eq_top_iff.mpr ?_
        rw [← h_iSup_mul]
        refine iSup_le fun i ↦ ?_
        calc (1 / (2 ^ n : ℝ≥0∞)) * μ (V k ∩ U i)
            ≤ ∑ j ∈ T, (1 / (2 ^ n : ℝ≥0∞)) * μ (V j ∩ U i) :=
              Finset.single_le_sum (f := fun j ↦ (1 / (2 ^ n : ℝ≥0∞)) * μ (V j ∩ U i))
                (fun _ _ ↦ bot_le) hkT
          _ = ∫⁻ x in U i, s n x ∂μ := (hs_res i).symm
          _ ≤ ∫⁻ x in U i, f x ∂μ :=
              setLIntegral_mono' (hU_open i).measurableSet fun x _ ↦ hs_le_f x
          _ ≤ ⨆ j : ι, ∫⁻ x in U j, f x ∂μ := le_iSup (fun j ↦ ∫⁻ x in U j, f x ∂μ) i
      exact h_rhs_top ▸ le_top
    · push Not at h_inf
      have hK_each : ∀ k ∈ T, ∃ i : ι,
          (1 / (2 ^ n : ℝ≥0∞)) * μ (V k) ≤
            (1 / (2 ^ n : ℝ≥0∞)) * μ (V k ∩ U i) + (ε : ℝ≥0∞) / (T.card + 1) := by
        intro k hkT
        have h_fin_k : (1 / (2 ^ n : ℝ≥0∞)) * μ (V k) < ⊤ :=
          ENNReal.mul_lt_top (ENNReal.div_lt_top ENNReal.one_ne_top (by positivity))
            (lt_top_iff_ne_top.mpr (h_inf k hkT))
        rcases eq_or_ne ((1 / (2 ^ n : ℝ≥0∞)) * μ (V k)) 0 with h0 | hne
        · exact ⟨Classical.arbitrary ι, by rw [h0]; exact bot_le⟩
        · have h_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / (T.card + 1) :=
            ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne'
              (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
          have h_sub_lt : (1 / (2 ^ n : ℝ≥0∞)) * μ (V k) - (ε : ℝ≥0∞) / (T.card + 1) <
              (1 / (2 ^ n : ℝ≥0∞)) * μ (V k) :=
            ENNReal.sub_lt_self h_fin_k.ne hne h_pos.ne'
          nth_rw 2 [h_open_eq (V k) (hV_open k)] at h_sub_lt
          rw [ENNReal.mul_iSup] at h_sub_lt
          obtain ⟨i, hi⟩ := lt_iSup_iff.mp h_sub_lt
          exact ⟨i, tsub_le_iff_right.mp hi.le⟩
      choose i_of hi_of using hK_each
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, ∀ (k : ℕ) (hk : k ∈ T), i_of k hk ≤ i₀ := by
        rcases T.eq_empty_or_nonempty with h_emp | h_ne
        · exact ⟨Classical.arbitrary ι, fun k hk ↦ (Finset.notMem_empty k (h_emp ▸ hk)).elim⟩
        · classical
          let g_i : {x : ℕ // x ∈ T} → ι := fun p ↦ i_of p.1 p.2
          let s_i : Finset ι := T.attach.image g_i
          have hs_ne : s_i.Nonempty := (Finset.attach_nonempty_iff.mpr h_ne).image g_i
          refine ⟨s_i.sup' hs_ne id, fun k hk ↦ ?_⟩
          exact Finset.le_sup' (s := s_i) id
            (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩)
      calc ∑ k ∈ T, (1 / (2 ^ n : ℝ≥0∞)) * μ (V k)
          ≤ ∑ k ∈ T, ((1 / (2 ^ n : ℝ≥0∞)) * μ (V k ∩ U i₀) + (ε : ℝ≥0∞) / (T.card + 1)) := by
            refine Finset.sum_le_sum fun k hk ↦ (hi_of k hk).trans ?_
            have hsub : V k ∩ U (i_of k hk) ⊆ V k ∩ U i₀ :=
              inter_subset_inter_right _ (hU_mono (hi₀ k hk))
            gcongr
        _ = (∑ k ∈ T, (1 / (2 ^ n : ℝ≥0∞)) * μ (V k ∩ U i₀)) +
              ∑ _k ∈ T, (ε : ℝ≥0∞) / (T.card + 1) := Finset.sum_add_distrib
        _ ≤ (⨆ i : ι, ∫⁻ x in U i, f x ∂μ) + ε := by
            rw [Finset.sum_const, nsmul_eq_mul, ← hs_res i₀]
            refine add_le_add ?_ ?_
            · exact le_iSup_of_le i₀ (setLIntegral_mono' (hU_open i₀).measurableSet
                fun x _ ↦ hs_le_f x)
            · rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
              exact ENNReal.div_le_of_le_mul (by
                have hle : (T.card : ℝ≥0∞) ≤ T.card + 1 := le_self_add
                simpa [mul_comm] using mul_le_mul_of_nonneg_right hle (bot_le : (0 : ℝ≥0∞) ≤ ε))
  have hf_le_liminf (x : X) : f x ≤ liminf (fun n ↦ s n x) atTop := by
    by_contra! h_lt
    let b : ℝ≥0∞ := liminf (fun n ↦ s n x) atTop
    have hb_ne_top : b ≠ ⊤ := h_lt.ne_top
    let b₀ : ℝ≥0 := b.toNNReal
    have hb_eq : b = (b₀ : ℝ≥0∞) := (ENNReal.coe_toNNReal hb_ne_top).symm
    obtain ⟨M, hM_gt, hM_lt⟩ : ∃ M : ℝ≥0, b₀ < M ∧ (M : ℝ≥0∞) < f x := by
      rcases eq_or_ne (f x) ⊤ with htop | hfin
      · exact ⟨b₀ + 1, lt_add_one b₀, by simp [htop]⟩
      · let d : ℝ≥0 := (f x).toNNReal
        have hbd : b₀ < d := by
          rw [← ENNReal.coe_lt_coe, ← hb_eq, ENNReal.coe_toNNReal hfin]
          exact h_lt
        have hlt_real : (b₀ : ℝ) < (b₀ + d : ℝ) / 2 ∧ (b₀ + d : ℝ) / 2 < d := by
          constructor <;> linarith [show (b₀ : ℝ) < d from hbd]
        refine ⟨(b₀ + d) / 2, NNReal.coe_lt_coe.mp (by push_cast; exact hlt_real.1), ?_⟩
        rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_lt_coe]
        exact NNReal.coe_lt_coe.mp (by push_cast; exact hlt_real.2)
    let b₁ : ℝ≥0 := (b₀ + M) / 2
    have hb₀_lt_b₁ : b₀ < b₁ := by
      rw [← NNReal.coe_lt_coe]; push_cast [b₁]; linarith [show (b₀ : ℝ) < M from hM_gt]
    have hb₁_lt_M : b₁ < M := by
      rw [← NNReal.coe_lt_coe]; push_cast [b₁]; linarith [show (b₀ : ℝ) < M from hM_gt]
    have hM_sub : (0 : ℝ) < (M : ℝ) - (b₁ : ℝ) := sub_pos.mpr hb₁_lt_M
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (M : ℝ)
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one hM_sub (by norm_num : (1 / 2 : ℝ) < 1)
    have h_ev : ∀ n ≥ max N₁ N₂, (b₁ : ℝ≥0∞) ≤ s n x := by
      intro n hn
      have hn1 : (M : ℝ) ≤ n := hN₁.trans (by exact_mod_cast le_trans (le_max_left _ _) hn)
      have hn2 : (1 / 2 : ℝ) ^ n < (M : ℝ) - (b₁ : ℝ) :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hn)).trans_lt
          hN₂
      let k₁ : ℕ := Nat.floor ((M : ℝ) * 2 ^ n)
      have hk₁_le_mul : (k₁ : ℝ) ≤ (M : ℝ) * 2 ^ n := Nat.floor_le (by positivity)
      have hmul_lt_k₁ : (M : ℝ) * 2 ^ n < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk₁_le_n : k₁ ≤ n * 2 ^ n := by
        have h1 : (k₁ : ℝ) ≤ (n : ℝ) * 2 ^ n :=
          hk₁_le_mul.trans (mul_le_mul_of_nonneg_right hn1 (by positivity))
        exact_mod_cast h1
      let t : Finset ℕ := (Finset.Ico 1 (n * 2 ^ n + 1)).filter fun k ↦
        ((k : ℝ≥0∞) / 2 ^ n) < f x
      have hsub_t : Finset.Ico 1 (k₁ + 1) ⊆ t := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨hk.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ
          (hk.2.trans_le (Nat.succ_le_succ hk₁_le_n)))⟩, ?_⟩
        have hk_le_M : ((k : ℝ≥0∞) / 2 ^ n) ≤ (M : ℝ≥0∞) := by
          have hk_real : (k : ℝ) / 2 ^ n ≤ (M : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            exact (by exact_mod_cast Nat.le_of_lt_succ hk.2 : (k : ℝ) ≤ k₁).trans hk₁_le_mul
          rw [← ENNReal.ofReal_coe_nnreal,
            show ((k : ℝ≥0∞) / 2 ^ n) = ENNReal.ofReal ((k : ℝ) / 2 ^ n) by
              simp [ENNReal.ofReal_div_of_pos]]
          exact ENNReal.ofReal_le_ofReal hk_real
        exact hk_le_M.trans_lt hM_lt
      have hs_ge : (k₁ : ℝ≥0∞) / 2 ^ n ≤ s n x := by
        have h_sum_t : (t.card : ℝ≥0∞) / 2 ^ n = s n x := by
          dsimp only [s, t]
          simp only [Set.indicator_apply]
          simp_rw [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
          have hflt : (∑ k ∈ Finset.Ico 1 (n * 2 ^ n + 1),
              if ((k : ℝ≥0∞) / 2 ^ n) < f x then (1 / (2 ^ n : ℝ≥0∞)) else 0) =
              ∑ _k ∈ t, (1 / (2 ^ n : ℝ≥0∞)) := (Finset.sum_filter _ _).symm
          rw [hflt, Finset.sum_const, nsmul_eq_mul, one_div, ← div_eq_mul_inv]
        rw [← h_sum_t]
        have hcard : k₁ ≤ t.card := by
          have := Finset.card_le_card hsub_t
          simpa using this
        gcongr
      have hb_lt_real : (b₁ : ℝ) < (k₁ : ℝ) / 2 ^ n := by
        have h2pow : (0 : ℝ) < 2 ^ n := by positivity
        have h1 : (M : ℝ) - (1 / 2 : ℝ) ^ n < (k₁ : ℝ) / 2 ^ n := by
          rw [lt_div_iff₀ h2pow, sub_mul, one_div, inv_pow, inv_mul_cancel₀ h2pow.ne']
          linarith
        linarith
      have hb_lt_enn : (b₁ : ℝ≥0∞) < (k₁ : ℝ≥0∞) / 2 ^ n := by
        rw [← ENNReal.ofReal_coe_nnreal,
          show ((k₁ : ℝ≥0∞) / 2 ^ n) = ENNReal.ofReal ((k₁ : ℝ) / 2 ^ n) by
            simp [ENNReal.ofReal_div_of_pos]]
        have hpos_k : 0 < (k₁ : ℝ) / 2 ^ n := lt_of_le_of_lt b₁.coe_nonneg hb_lt_real
        exact (ENNReal.ofReal_lt_ofReal_iff hpos_k).mpr hb_lt_real
      exact (hb_lt_enn.trans_le hs_ge).le
    have hb₁_le : (b₁ : ℝ≥0∞) ≤ b :=
      le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨max N₁ N₂, h_ev⟩)
    exact (hb_eq ▸ ENNReal.coe_lt_coe.mpr hb₀_lt_b₁).not_ge hb₁_le
  calc ∫⁻ x, f x ∂μ
      ≤ ∫⁻ x, liminf (fun n ↦ s n x) atTop ∂μ := lintegral_mono hf_le_liminf
    _ ≤ liminf (fun n ↦ ∫⁻ x, s n x ∂μ) atTop := lintegral_liminf_le hs_meas
    _ ≤ ⨆ i : ι, ∫⁻ x in U i, f x ∂μ :=
        liminf_le_of_frequently_le' (Frequently.of_forall hs_le_sup)

end RestrictedRegularHaar

end Papers.arxiv_2307_12007
