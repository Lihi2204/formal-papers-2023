module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10083.Model

import Mathlib.MeasureTheory.SetAlgebra
import TauCeti.Probability.Exchangeability.AdjacentTranspositions
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const

/-!
# Predictive Exchangeability and I.I.D. MVPS Characterization

This module proves the predictive characterization of sequence exchangeability
(Fortini–Ladelli–Regazzini) as stated in Sariev and Savov (`arXiv:2305.10083v4`), specializes it
to measure-valued Pólya urn sequences (MVPS) via automatic one-step permutation invariance, and
characterizes i.i.d. MVPSs in terms of $\nu$-almost-everywhere equality of `normalizeKernel R` with
the base probability measure $\nu$.

## Main declarations

- `Papers.arxiv_2305_10083.condDistrib_pair_eq_swap_iff_blockLaw_swap`,
  `Papers.arxiv_2305_10083.exchangeable_iff_predictive_condDistrib`,
  `Papers.arxiv_2305_10083.exchangeable_iff_predictive_characterization`:
  predictive characterization of sequence exchangeability via initial pair symmetry, two-step
  predictive symmetry, and one-step permutation invariance.
- `Papers.arxiv_2305_10083.IsMVPS.hasCondDistrib_comp_perm`,
  `Papers.arxiv_2305_10083.IsMVPS.exchangeable_iff_twoStep_symm`:
  MVPS specialization showing that an MVPS is exchangeable if and only if $(X_0, X_1) \sim
  (X_1, X_0)$ and the two-step ahead predictive distributions are symmetric.
- `Papers.arxiv_2305_10083.IsMVPS.iIndepFun_and_identDistrib_iff`,
  `Papers.arxiv_2305_10083.IsMVPS.iIndepFun_and_identDistrib_iff_real`:
  characterization of i.i.d. MVPSs via almost-everywhere equality of `normalizeKernel R` with $\nu$.

## Source correspondence

- Section 2.1, Theorem 2.1 and Equations (2.2)–(2.3) (lines 152–162) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `exchangeable_iff_predictive_condDistrib`, `exchangeable_iff_predictive_characterization`,
  `IsMVPS.exchangeable_iff_twoStep_symm`.
- Section 3.1, Proposition 3.1 and Equation (3.1) (lines 201–206) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `IsMVPS.iIndepFun_and_identDistrib_iff`, `IsMVPS.iIndepFun_and_identDistrib_iff_real`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2305_10083

/-! ### 1. Predictive Characterization of Exchangeability -/

section PredictiveCharacterization

private def prefixPairEquiv (𝕏 : Type*) [MeasurableSpace 𝕏] (n : ℕ) :
    ((Fin n → 𝕏) × (𝕏 × 𝕏)) ≃ᵐ (Fin (n + 2) → 𝕏) :=
  ((MeasurableEquiv.prodAssoc (α := Fin n → 𝕏) (β := 𝕏) (γ := 𝕏)).symm.trans
    ((prodSnocEquiv 𝕏 n).prodCongr (MeasurableEquiv.refl 𝕏))).trans (prodSnocEquiv 𝕏 (n + 1))

private lemma prefixPairEquiv_apply {𝕏 : Type*} [MeasurableSpace 𝕏]
    (n : ℕ) (xs : Fin n → 𝕏) (a b : 𝕏) :
    prefixPairEquiv 𝕏 n (xs, (a, b)) = Fin.snoc (Fin.snoc xs a) b := by
  change prodSnocEquiv 𝕏 (n + 1) (prodSnocEquiv 𝕏 n (xs, a), b) = _
  rw [prodSnocEquiv_apply, prodSnocEquiv_apply]

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

private lemma map_pair_eq_swap_iff_blockLaw_swap {P : Measure Ω}
    {X : ℕ → Ω → 𝕏} (hX : ∀ n, Measurable (X n)) :
    (P.map (fun ω ↦ (X 0 ω, X 1 ω)) = P.map (fun ω ↦ (X 1 ω, X 0 ω))) ↔
      TauCeti.Probability.blockLaw P X (fun j : Fin 2 ↦ (Equiv.swap (0 : Fin 2) 1 j).val) =
        TauCeti.Probability.prefixLaw P X 2 := by
  let e : (𝕏 × 𝕏) ≃ᵐ (Fin 2 → 𝕏) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨a, b⟩ ↦ rfl
      right_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl
      measurable_toFun := by
        refine Measurable.of_eval fun i ↦ ?_
        fin_cases i
        · simpa using measurable_fst
        · simpa using measurable_snd
      measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1) }
  have he1 : (e : (𝕏 × 𝕏) → (Fin 2 → 𝕏)) ∘ (fun ω ↦ (X 0 ω, X 1 ω)) =
      fun ω (j : Fin 2) ↦ X j.val ω := by
    ext ω j
    fin_cases j <;> rfl
  have he2 : (e : (𝕏 × 𝕏) → (Fin 2 → 𝕏)) ∘ (fun ω ↦ (X 1 ω, X 0 ω)) =
      fun ω (j : Fin 2) ↦ X (Equiv.swap (0 : Fin 2) 1 j).val ω := by
    ext ω j
    fin_cases j <;> rfl
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def, ← he1, ← he2,
    ← Measure.map_map e.measurable ((hX 0).prodMk (hX 1)),
    ← Measure.map_map e.measurable ((hX 1).prodMk (hX 0))]
  constructor
  · intro h
    rw [h]
  · intro h
    have hinv := congrArg (Measure.map e.symm) h.symm
    rwa [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable,
      show (e.symm : (Fin 2 → 𝕏) → (𝕏 × 𝕏)) ∘ e = id from funext e.left_inv,
      Measure.map_id, Measure.map_id] at hinv

/-- On a standard Borel space $\mathbb{X}$ with probability measure $P$, the two-step predictive
symmetry condition
`condDistrib (fun ω ↦ (X n ω, X (n + 1) ω)) (prefixTuple X n) P =ᵐ[prefixLaw P X n]`
`condDistrib (fun ω ↦ (X (n + 1) ω, X n ω)) (prefixTuple X n) P`
is equivalent to invariance of the $(n + 2)$-dimensional prefix law under the last adjacent
transposition `Equiv.swap ⟨n, _⟩ ⟨n + 1, _⟩`. -/
lemma condDistrib_pair_eq_swap_iff_blockLaw_swap [StandardBorelSpace 𝕏] [Nonempty 𝕏]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝕏}
    (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    (condDistrib (fun ω ↦ (X n ω, X (n + 1) ω)) (prefixTuple X n) P =ᵐ[P.map (prefixTuple X n)]
      condDistrib (fun ω ↦ (X (n + 1) ω, X n ω)) (prefixTuple X n) P) ↔
      TauCeti.Probability.blockLaw P X
          (fun j : Fin (n + 2) ↦
            (Equiv.swap (⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ : Fin (n + 2))
              (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) j).val) =
        TauCeti.Probability.prefixLaw P X (n + 2) := by
  have hm_pref : Measurable (prefixTuple X n) := measurable_prefixTuple hX n
  have hm12 : Measurable fun ω ↦ (X n ω, X (n + 1) ω) := (hX n).prodMk (hX (n + 1))
  have hm21 : Measurable fun ω ↦ (X (n + 1) ω, X n ω) := (hX (n + 1)).prodMk (hX n)
  have hjoint_iff :
      (condDistrib (fun ω ↦ (X n ω, X (n + 1) ω)) (prefixTuple X n) P =ᵐ[P.map (prefixTuple X n)]
        condDistrib (fun ω ↦ (X (n + 1) ω, X n ω)) (prefixTuple X n) P) ↔
        P.map (fun ω ↦ (prefixTuple X n ω, (X n ω, X (n + 1) ω))) =
          P.map (fun ω ↦ (prefixTuple X n ω, (X (n + 1) ω, X n ω))) := by
    constructor
    · intro hae
      have h1 : P.map (fun ω ↦ (prefixTuple X n ω, (X n ω, X (n + 1) ω))) =
          (P.map (prefixTuple X n)) ⊗ₘ
            condDistrib (fun ω ↦ (X n ω, X (n + 1) ω)) (prefixTuple X n) P :=
        (compProd_map_condDistrib hm_pref.aemeasurable hm12.aemeasurable).symm
      have h2 : P.map (fun ω ↦ (prefixTuple X n ω, (X (n + 1) ω, X n ω))) =
          (P.map (prefixTuple X n)) ⊗ₘ
            condDistrib (fun ω ↦ (X (n + 1) ω, X n ω)) (prefixTuple X n) P :=
        (compProd_map_condDistrib hm_pref.aemeasurable hm21.aemeasurable).symm
      rw [h1, h2]
      exact Measure.compProd_congr hae
    · intro hmap
      exact condDistrib_ae_eq_of_measure_eq_compProd hm_pref.aemeasurable hm12.aemeasurable
        (by rw [hmap, compProd_map_condDistrib hm_pref.aemeasurable hm21.aemeasurable])
  let e := prefixPairEquiv 𝕏 n
  have he1 : (e : ((Fin n → 𝕏) × (𝕏 × 𝕏)) → (Fin (n + 2) → 𝕏)) ∘
      (fun ω ↦ (prefixTuple X n ω, (X n ω, X (n + 1) ω))) =
      fun ω (j : Fin (n + 2)) ↦ X j.val ω := by
    ext ω j
    simp only [e, Function.comp_apply, prefixPairEquiv_apply]
    refine Fin.lastCases (by simp) (fun k ↦ ?_) j
    rw [Fin.snoc_castSucc]
    refine Fin.lastCases (by simp) (fun m ↦ by simp [prefixTuple_apply]) k
  have he2 : (e : ((Fin n → 𝕏) × (𝕏 × 𝕏)) → (Fin (n + 2) → 𝕏)) ∘
      (fun ω ↦ (prefixTuple X n ω, (X (n + 1) ω, X n ω))) =
      fun ω (j : Fin (n + 2)) ↦
        X (Equiv.swap (⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ : Fin (n + 2))
          (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) j).val ω := by
    ext ω j
    simp only [e, Function.comp_apply, prefixPairEquiv_apply]
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have hswap : Equiv.swap (⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ : Fin (n + 2))
          (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) (Fin.last (n + 1)) =
          ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ :=
        Equiv.swap_apply_right _ _
      simp [hswap]
    · rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun m ↦ ?_) k
      · have hcast : (Fin.last n : Fin (n + 1)).castSucc =
            ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := by
          ext; simp
        rw [hcast, Equiv.swap_apply_left]
        simp
      · have hne1 : m.castSucc.castSucc ≠ ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := by
          intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
        have hne2 : m.castSucc.castSucc ≠ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
          intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        simp [prefixTuple_apply]
  rw [hjoint_iff, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def, ← he1, ← he2,
    ← Measure.map_map e.measurable (hm_pref.prodMk hm12),
    ← Measure.map_map e.measurable (hm_pref.prodMk hm21)]
  constructor
  · intro h
    rw [h]
  · intro h
    have hinv := congrArg (Measure.map e.symm) h.symm
    rwa [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable,
      show (e.symm : (Fin (n + 2) → 𝕏) → ((Fin n → 𝕏) × (𝕏 × 𝕏))) ∘ e = id from
        funext e.left_inv,
      Measure.map_id, Measure.map_id] at hinv

private lemma comp_perm_condDistrib_eq_of_perm_invariance [StandardBorelSpace 𝕏] [Nonempty 𝕏]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝕏} (hX : ∀ n, Measurable (X n))
    (n : ℕ) (σ : Equiv.Perm (Fin n))
    (hperm_law : (P.map (prefixTuple X n)).map (fun xs : Fin n → 𝕏 ↦ xs ∘ σ) =
      P.map (prefixTuple X n)) :
    P.map (fun ω ↦ (prefixTuple X n ω ∘ σ, X n ω)) =
      (P.map (prefixTuple X n)) ⊗ₘ
        ((condDistrib (X n) (prefixTuple X n) P).comap
          (fun xs : Fin n → 𝕏 ↦ xs ∘ σ.symm)
          (Measurable.of_eval fun i ↦ measurable_pi_apply (σ.symm i))) := by
  have hf_meas : Measurable (fun xs : Fin n → 𝕏 ↦ xs ∘ σ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have hg_meas : Measurable (fun xs : Fin n → 𝕏 ↦ xs ∘ σ.symm) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ.symm i)
  have hpair_eq : (fun ω ↦ (prefixTuple X n ω ∘ σ, X n ω)) =
      Prod.map (fun xs : Fin n → 𝕏 ↦ xs ∘ σ) id ∘
        (fun ω ↦ (prefixTuple X n ω, X n ω)) := rfl
  rw [hpair_eq, ← Measure.map_map (hf_meas.prodMap measurable_id)
    ((measurable_prefixTuple hX n).prodMk (hX n)),
    ← compProd_map_condDistrib (measurable_prefixTuple hX n).aemeasurable (hX n).aemeasurable]
  ext S hS
  rw [Measure.map_apply (hf_meas.prodMap measurable_id) hS,
    Measure.compProd_apply (measurableSet_preimage (hf_meas.prodMap measurable_id) hS),
    Measure.compProd_apply hS]
  have hpre : ∀ xs : Fin n → 𝕏,
      Prod.mk xs ⁻¹' (Prod.map (fun ys : Fin n → 𝕏 ↦ ys ∘ σ) id ⁻¹' S) =
        Prod.mk (xs ∘ σ) ⁻¹' S := fun xs ↦ by
    ext y; simp
  simp_rw [hpre]
  let κg := (condDistrib (X n) (prefixTuple X n) P).comap
    (fun ys : Fin n → 𝕏 ↦ ys ∘ σ.symm) hg_meas
  have hκg_comp : ∀ xs : Fin n → 𝕏,
      κg (xs ∘ σ) (Prod.mk (xs ∘ σ) ⁻¹' S) =
        condDistrib (X n) (prefixTuple X n) P xs (Prod.mk (xs ∘ σ) ⁻¹' S) := fun xs ↦ by
    have hcomp_id : (xs ∘ σ) ∘ σ.symm = xs := by
      ext i; simp [Function.comp_apply]
    simp only [κg, Kernel.comap_apply, hcomp_id]
  have hm_int : Measurable fun ys : Fin n → 𝕏 ↦ κg ys (Prod.mk ys ⁻¹' S) :=
    Kernel.measurable_kernel_prodMk_left hS
  conv_rhs => rw [← hperm_law, lintegral_map hm_int hf_meas]
  exact lintegral_congr fun xs ↦ (hκg_comp xs).symm

private lemma map_prefixTuple_comp_perm_eq {P : Measure Ω}
    {X : ℕ → Ω → 𝕏} (hX : ∀ n, Measurable (X n)) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hex : TauCeti.Probability.blockLaw P X (fun i : Fin n ↦ (σ i).val) =
      TauCeti.Probability.prefixLaw P X n) :
    (P.map (prefixTuple X n)).map (fun xs : Fin n → 𝕏 ↦ xs ∘ σ) = P.map (prefixTuple X n) := by
  have hf_meas : Measurable (fun xs : Fin n → 𝕏 ↦ xs ∘ σ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  rw [Measure.map_map hf_meas (measurable_prefixTuple hX n)]
  have hcomp : (fun xs : Fin n → 𝕏 ↦ xs ∘ σ) ∘ prefixTuple X n =
      fun ω (i : Fin n) ↦ X (σ i).val ω := by
    ext ω i; simp [prefixTuple_apply]
  rw [hcomp]
  simpa [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    prefixTuple_def] using hex

private lemma blockLaw_swap_eq_of_prefix_comp_perm [StandardBorelSpace 𝕏] [Nonempty 𝕏]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝕏} (hX : ∀ n, Measurable (X n))
    {n : ℕ} (i : Fin (n + 1)) (hi_lt : i.1 < n)
    (hexch_n1 : TauCeti.Probability.ExchangeableAt P X (n + 1))
    (hcd_perm :
      let σ : Equiv.Perm (Fin (n + 1)) :=
        Equiv.swap (⟨i.1, hi_lt⟩ : Fin n).castSucc (⟨i.1, hi_lt⟩ : Fin n).succ
      condDistrib (X (n + 1)) (prefixTuple X (n + 1)) P =ᵐ[P.map (prefixTuple X (n + 1))]
        (condDistrib (X (n + 1)) (prefixTuple X (n + 1)) P).comap
          (fun xs : Fin (n + 1) → 𝕏 ↦ xs ∘ σ.symm)
          (Measurable.of_eval fun k ↦ measurable_pi_apply (σ.symm k))) :
    TauCeti.Probability.blockLaw P X (fun j : Fin (n + 2) ↦ (Equiv.swap i.castSucc i.succ j).val) =
      TauCeti.Probability.prefixLaw P X (n + 2) := by
  let i' : Fin n := ⟨i.1, hi_lt⟩
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i'.castSucc i'.succ
  have hf_meas : Measurable (fun xs : Fin (n + 1) → 𝕏 ↦ xs ∘ σ) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (σ k)
  have hg_meas : Measurable (fun xs : Fin (n + 1) → 𝕏 ↦ xs ∘ σ.symm) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (σ.symm k)
  have hperm_pref :
      (P.map (prefixTuple X (n + 1))).map (fun xs : Fin (n + 1) → 𝕏 ↦ xs ∘ σ) =
        P.map (prefixTuple X (n + 1)) :=
    map_prefixTuple_comp_perm_eq hX σ (hexch_n1.permute σ)
  have hcomp_prod :
      P.map (fun ω ↦ (prefixTuple X (n + 1) ω, X (n + 1) ω)) =
        P.map (fun ω ↦ (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω)) := by
    have h1 := (compProd_map_condDistrib (μ := P)
      (measurable_prefixTuple hX (n + 1)).aemeasurable (hX (n + 1)).aemeasurable).symm
    have h2 := comp_perm_condDistrib_eq_of_perm_invariance hX (n + 1) σ hperm_pref
    rw [h1, h2]
    exact Measure.compProd_congr hcd_perm
  let e := prodSnocEquiv 𝕏 (n + 1)
  have he1 : (e : ((Fin (n + 1) → 𝕏) × 𝕏) → (Fin (n + 2) → 𝕏)) ∘
      (fun ω ↦ (prefixTuple X (n + 1) ω, X (n + 1) ω)) =
      fun ω (j : Fin (n + 2)) ↦ X j.val ω := by
    ext ω j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [e, prefixTuple_apply]
  have he2 : (e : ((Fin (n + 1) → 𝕏) × 𝕏) → (Fin (n + 2) → 𝕏)) ∘
      (fun ω ↦ (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω)) =
      fun ω (j : Fin (n + 2)) ↦ X (Equiv.swap i.castSucc i.succ j).val ω := by
    ext ω j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have hne1 : i.castSucc ≠ Fin.last (n + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last i)
      have hne2 : i.succ ≠ Fin.last (n + 1) := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_succ, Fin.val_last] at hv
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm]
      simp [e]
    · change e (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω) k.castSucc = _
      simp only [e, prodSnocEquiv_apply, Fin.snoc_castSucc, Function.comp_apply,
        prefixTuple_apply]
      have hswap_cast : (Equiv.swap i.castSucc i.succ k.castSucc).val = (σ k).val := by
        dsimp only [σ]
        by_cases h1 : k = i'.castSucc
        · subst h1
          have h1' : (i'.castSucc : Fin (n + 1)).castSucc = i.castSucc := Fin.ext rfl
          rw [h1', Equiv.swap_apply_left, Equiv.swap_apply_left]
          rfl
        · by_cases h2 : k = i'.succ
          · subst h2
            have h2' : (i'.succ : Fin (n + 1)).castSucc = i.succ := Fin.ext rfl
            rw [h2', Equiv.swap_apply_right, Equiv.swap_apply_right]
            rfl
          · have h1' : k.castSucc ≠ i.castSucc := fun heq ↦
              h1 (Fin.ext (by simpa [i'] using congrArg Fin.val heq))
            have h2' : k.castSucc ≠ i.succ := fun heq ↦
              h2 (Fin.ext (by simpa [i'] using congrArg Fin.val heq))
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
            rfl
      rw [hswap_cast]
  have he2_map :
      P.map (fun ω (j : Fin (n + 2)) ↦ X (Equiv.swap i.castSucc i.succ j).val ω) =
        (P.map (fun ω ↦ (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω))).map e := by
    have hm_pair : Measurable fun ω ↦ (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω) :=
      (hf_meas.comp (measurable_prefixTuple hX (n + 1))).prodMk (hX (n + 1))
    rw [Measure.map_map e.measurable hm_pair, he2]
  have he1_map :
      P.map (fun ω (j : Fin (n + 2)) ↦ X j.val ω) =
        (P.map (fun ω ↦ (prefixTuple X (n + 1) ω, X (n + 1) ω))).map e := by
    rw [Measure.map_map e.measurable
      ((measurable_prefixTuple hX (n + 1)).prodMk (hX (n + 1))), he1]
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def, he1_map, he2_map, hcomp_prod]

/-- **Fortini–Ladelli–Regazzini predictive characterization of exchangeability**
(conditional-distribution form): a sequence $X : \mathbb{N} \to \Omega \to \mathbb{X}$ taking values
in a standard Borel space $\mathbb{X}$ is exchangeable (`TauCeti.Probability.Exchangeable`) on
$(\Omega, P)$ if and only if
1. $(X_0, X_1) \sim (X_1, X_0)$,
2. for every $n \ge 1$, the two-step ahead conditional distribution given $(X_0, \dots, X_{n-1})$
   is symmetric in $(X_n, X_{n+1})$ $(P \circ (X_0, \dots, X_{n-1})^{-1})$-almost surely, and
3. for every $n \ge 1$ and every $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, the one-step
   conditional distribution satisfies `condDistrib (X n) (prefixTuple X n) P (x ∘ σ) =`
   `condDistrib (X n) (prefixTuple X n) P x` for `prefixLaw P X n`-almost every $x$. -/
theorem exchangeable_iff_predictive_condDistrib [StandardBorelSpace 𝕏] [Nonempty 𝕏]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝕏} (hX : ∀ n, Measurable (X n)) :
    TauCeti.Probability.Exchangeable P X ↔
      P.map (fun ω ↦ (X 0 ω, X 1 ω)) = P.map (fun ω ↦ (X 1 ω, X 0 ω)) ∧
      (∀ (n : ℕ), 1 ≤ n →
        condDistrib (fun ω ↦ (X n ω, X (n + 1) ω)) (prefixTuple X n) P =ᵐ[P.map (prefixTuple X n)]
          condDistrib (fun ω ↦ (X (n + 1) ω, X n ω)) (prefixTuple X n) P) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ σ : Equiv.Perm (Fin n),
        ∀ᵐ xs ∂TauCeti.Probability.prefixLaw P X n,
          condDistrib (X n) (prefixTuple X n) P (xs ∘ σ) =
            condDistrib (X n) (prefixTuple X n) P xs) := by
  constructor
  · intro hexch
    refine ⟨?_, ?_, ?_⟩
    · exact (map_pair_eq_swap_iff_blockLaw_swap hX).mpr
        ((hexch.exchangeableAt 2).permute (Equiv.swap 0 1))
    · intro n _
      exact (condDistrib_pair_eq_swap_iff_blockLaw_swap hX n).mpr
        ((hexch.exchangeableAt (n + 2)).permute _)
    · intro n _ σ
      have hperm_law : (P.map (prefixTuple X n)).map (fun xs : Fin n → 𝕏 ↦ xs ∘ σ.symm) =
          P.map (prefixTuple X n) :=
        map_prefixTuple_comp_perm_eq hX σ.symm ((hexch.exchangeableAt n).permute σ.symm)
      have hcomp_perm : P.map (fun ω ↦ (prefixTuple X n ω ∘ σ.symm, X n ω)) =
          P.map (fun ω ↦ (prefixTuple X n ω, X n ω)) := by
        let e : (Fin (n + 1) → 𝕏) ≃ᵐ ((Fin n → 𝕏) × 𝕏) := (prodSnocEquiv 𝕏 n).symm
        have hperm_idx : Measurable fun ω (i : Fin (n + 1)) ↦
            X (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin n ↦ (σ.symm j).val) n i) ω :=
          Measurable.of_eval fun i ↦ by
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [Fin.snoc_last]; exact hX n
            · simp only [Fin.snoc_castSucc]; exact hX (σ.symm j).val
        have hf1 : (e : (Fin (n + 1) → 𝕏) → ((Fin n → 𝕏) × 𝕏)) ∘
            (fun ω (i : Fin (n + 1)) ↦
              X (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin n ↦ (σ.symm j).val) n i) ω) =
            fun ω ↦ (prefixTuple X n ω ∘ σ.symm, X n ω) := by
          ext ω
          · simp [e, Fin.init_def, prefixTuple_apply]
          · simp [e]
        have hf2 : (e : (Fin (n + 1) → 𝕏) → ((Fin n → 𝕏) × 𝕏)) ∘
            (fun ω (i : Fin (n + 1)) ↦ X i.val ω) =
            fun ω ↦ (prefixTuple X n ω, X n ω) := by
          ext ω
          · simp [e, Fin.init_def, prefixTuple_apply]
          · simp [e]
        have h1 : P.map (fun ω ↦ (prefixTuple X n ω ∘ σ.symm, X n ω)) =
            (TauCeti.Probability.blockLaw P X
              (Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin n ↦ (σ.symm i).val) n)).map e := by
          rw [TauCeti.Probability.blockLaw_def, Measure.map_map e.measurable hperm_idx]
          exact congrArg (fun f ↦ P.map f) hf1.symm
        have h2 : P.map (fun ω ↦ (prefixTuple X n ω, X n ω)) =
            (TauCeti.Probability.prefixLaw P X (n + 1)).map e := by
          rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
            Measure.map_map e.measurable (Measurable.of_eval fun i ↦ hX i.val)]
          exact congrArg (fun f ↦ P.map f) hf2.symm
        let τ : Equiv.Perm (Fin (n + 1)) :=
          { toFun := Fin.lastCases (Fin.last n) fun i ↦ (σ.symm i).castSucc
            invFun := Fin.lastCases (Fin.last n) fun i ↦ (σ i).castSucc
            left_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
            right_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
        have hτ_eq : (fun j : Fin (n + 1) ↦ (τ j).val) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin n ↦ (σ.symm i).val) n := by
          ext j
          refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [τ]
        rw [h1, h2, ← hτ_eq, (hexch.exchangeableAt (n + 1)).permute τ]
      have hcd_comap :
          condDistrib (X n) (prefixTuple X n) P =ᵐ[P.map (prefixTuple X n)]
            (condDistrib (X n) (prefixTuple X n) P).comap
              (fun xs : Fin n → 𝕏 ↦ xs ∘ σ)
              (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)) := by
        refine condDistrib_ae_eq_of_measure_eq_compProd (measurable_prefixTuple hX n).aemeasurable
          (hX n).aemeasurable ?_
        have hinv := comp_perm_condDistrib_eq_of_perm_invariance hX n σ.symm hperm_law
        rw [Equiv.symm_symm] at hinv
        rw [← hinv, hcomp_perm]
      rw [← map_prefixTuple_eq_prefixLaw]
      exact hcd_comap.symm
  · rintro ⟨hpair, htwo, hone⟩
    refine TauCeti.Probability.Exchangeable.of_forall_adjacent_swap
      (fun i ↦ (hX i).aemeasurable) fun n i ↦ ?_
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      by_cases hi_last : i = Fin.last n
      · subst hi_last
        rcases n with _ | n
        · exact (map_pair_eq_swap_iff_blockLaw_swap hX).mp hpair
        · have hswap_eq :
              (fun j : Fin (n + 2 + 1) ↦
                (Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 1)).succ j).val) =
              (fun j : Fin (n + 2 + 1) ↦
                (Equiv.swap (⟨n + 1, by omega⟩ : Fin (n + 2 + 1))
                  (⟨n + 2, by omega⟩ : Fin (n + 2 + 1)) j).val) := rfl
          rw [hswap_eq]
          exact (condDistrib_pair_eq_swap_iff_blockLaw_swap hX (n + 1)).mp
            (htwo (n + 1) (Nat.le_add_left 1 n))
      · have hi_lt : i.1 < n := by
          have := i.isLt
          have hne : i.1 ≠ n := fun h ↦ hi_last (Fin.ext h)
          omega
        let i' : Fin n := ⟨i.1, hi_lt⟩
        have hexch_n1 : TauCeti.Probability.ExchangeableAt P X (n + 1) :=
          TauCeti.Probability.ExchangeableAt.of_forall_adjacent_swap
            (fun k ↦ (hX k.val).aemeasurable) ih
        let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i'.castSucc i'.succ
        have hσ_ae := hone (n + 1) (Nat.succ_pos n) σ.symm
        rw [← map_prefixTuple_eq_prefixLaw] at hσ_ae
        refine blockLaw_swap_eq_of_prefix_comp_perm hX i hi_lt hexch_n1 ?_
        filter_upwards [hσ_ae] with xs hxs
        exact hxs.symm

/-- Equivalence between almost-everywhere equality of the swapped two-step conditional
distributions and conditional-expectation symmetry on measurable rectangles. -/
lemma condDistrib_pair_eq_swap_iff_condExp_rect [StandardBorelSpace 𝕏] [Nonempty 𝕏]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝕏} (hX : ∀ n, Measurable (X n))
    (n : ℕ) :
    (condDistrib (fun ω ↦ (X n ω, X (n + 1) ω)) (prefixTuple X n) P =ᵐ[P.map (prefixTuple X n)]
      condDistrib (fun ω ↦ (X (n + 1) ω, X n ω)) (prefixTuple X n) P) ↔
      ∀ A B : Set 𝕏, MeasurableSet A → MeasurableSet B →
        P⟦(fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (A ×ˢ B) | prefixSigma X n⟧ =ᵐ[P]
          P⟦(fun ω ↦ (X (n + 1) ω, X n ω)) ⁻¹' (A ×ˢ B) | prefixSigma X n⟧ := by
  have hm_pref : Measurable (prefixTuple X n) := measurable_prefixTuple hX n
  have hm12 : Measurable fun ω ↦ (X n ω, X (n + 1) ω) := (hX n).prodMk (hX (n + 1))
  have hm21 : Measurable fun ω ↦ (X (n + 1) ω, X n ω) := (hX (n + 1)).prodMk (hX n)
  let κ1 := condDistrib (fun ω ↦ (X n ω, X (n + 1) ω)) (prefixTuple X n) P
  let κ2 := condDistrib (fun ω ↦ (X (n + 1) ω, X n ω)) (prefixTuple X n) P
  constructor
  · intro hae A B hA hB
    have hcd1 := condDistrib_ae_eq_condExp (μ := P) hm_pref hm12 (hA.prod hB)
    have hcd2 := condDistrib_ae_eq_condExp (μ := P) hm_pref hm21 (hA.prod hB)
    have hae_ω : ∀ᵐ ω ∂P, κ1 (prefixTuple X n ω) = κ2 (prefixTuple X n ω) :=
      ae_of_ae_map hm_pref.aemeasurable hae
    rw [prefixSigma_def]
    change P[((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (prefixTuple X n) inferInstance] =ᵐ[P]
      P[((fun ω ↦ (X (n + 1) ω, X n ω)) ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (prefixTuple X n) inferInstance]
    filter_upwards [hcd1, hcd2, hae_ω] with ω h1 h2 h3
    rw [← h1, ← h2, h3]
  · intro hrect
    have hrect_ae : ∀ A B : Set 𝕏, MeasurableSet A → MeasurableSet B →
        ∀ᵐ xs ∂P.map (prefixTuple X n), κ1 xs (A ×ˢ B) = κ2 xs (A ×ˢ B) := by
      intro A B hA hB
      have hcd1 := condDistrib_ae_eq_condExp (μ := P) hm_pref hm12 (hA.prod hB)
      have hcd2 := condDistrib_ae_eq_condExp (μ := P) hm_pref hm21 (hA.prod hB)
      have hrect_AB' := hrect A B hA hB
      rw [prefixSigma_def] at hrect_AB'
      have hrect_AB :
          P[((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap (prefixTuple X n) inferInstance] =ᵐ[P]
            P[((fun ω ↦ (X (n + 1) ω, X n ω)) ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap (prefixTuple X n) inferInstance] := hrect_AB'
      have hae_ω : ∀ᵐ ω ∂P, (κ1 (prefixTuple X n ω)).real (A ×ˢ B) =
          (κ2 (prefixTuple X n ω)).real (A ×ˢ B) := by
        filter_upwards [hcd1, hcd2, hrect_AB] with ω h1 h2 h3
        rw [h1, h3, ← h2]
      have hm_eq : MeasurableSet {xs | (κ1 xs).real (A ×ˢ B) = (κ2 xs).real (A ×ˢ B)} :=
        (Kernel.measurable_coe κ1 (hA.prod hB)).ennreal_toReal.stronglyMeasurable
          |>.measurableSet_eq_fun
            (Kernel.measurable_coe κ2 (hA.prod hB)).ennreal_toReal.stronglyMeasurable
      have hmap_real : ∀ᵐ xs ∂P.map (prefixTuple X n),
          (κ1 xs).real (A ×ˢ B) = (κ2 xs).real (A ×ˢ B) :=
        (ae_map_iff hm_pref.aemeasurable hm_eq).mpr hae_ω
      filter_upwards [hmap_real] with xs hxs
      rw [measureReal_def, measureReal_def,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top (κ1 xs) _)
          (measure_ne_top (κ2 xs) _)] at hxs
      exact hxs
    let C₁ : Set (Set 𝕏) := insert Set.univ (countableGeneratingSet 𝕏)
    have hC₁_meas : ∀ A ∈ C₁, MeasurableSet A := by
      rintro A (rfl | hA)
      · exact MeasurableSet.univ
      · exact measurableSet_countableGeneratingSet hA
    have hC₁_gen : MeasurableSpace.generateFrom C₁ = (inferInstance : MeasurableSpace 𝕏) := by
      refine le_antisymm ?_ ?_
      · exact MeasurableSpace.generateFrom_le hC₁_meas
      · rw [← generateFrom_countableGeneratingSet (α := 𝕏)]
        exact MeasurableSpace.generateFrom_mono (Set.subset_insert Set.univ _)
    have hgen_rect :
        MeasurableSpace.generateFrom {S : Set (𝕏 × 𝕏) | ∃ A ∈ generateSetAlgebra C₁,
          ∃ B ∈ generateSetAlgebra C₁, S = A ×ˢ B} =
          (inferInstance : MeasurableSpace (𝕏 × 𝕏)) := by
      refine le_antisymm ?_ ?_
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨A, hA, B, hB, rfl⟩
        have hAm : MeasurableSet A := by
          change MeasurableSet[(inferInstance : MeasurableSpace 𝕏)] A
          rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
          exact MeasurableSpace.measurableSet_generateFrom hA
        have hBm : MeasurableSet B := by
          change MeasurableSet[(inferInstance : MeasurableSpace 𝕏)] B
          rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
          exact MeasurableSpace.measurableSet_generateFrom hB
        exact hAm.prod hBm
      · refine sup_le ?_ ?_
        · change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace 𝕏) ≤ _
          rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁), comap_le_iff_le_map]
          refine MeasurableSpace.generateFrom_le fun A hA ↦
            MeasurableSpace.measurableSet_generateFrom ?_
          exact ⟨A, hA, Set.univ, self_subset_generateSetAlgebra (Set.mem_insert _ _),
            by ext ⟨x, y⟩; simp⟩
        · change MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace 𝕏) ≤ _
          rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁), comap_le_iff_le_map]
          refine MeasurableSpace.generateFrom_le fun B hB ↦
            MeasurableSpace.measurableSet_generateFrom ?_
          exact ⟨Set.univ, self_subset_generateSetAlgebra (Set.mem_insert _ _), B, hB,
            by ext ⟨x, y⟩; simp⟩
    have hπ : IsPiSystem {S : Set (𝕏 × 𝕏) | ∃ A ∈ generateSetAlgebra C₁,
        ∃ B ∈ generateSetAlgebra C₁, S = A ×ˢ B} := by
      rintro _ ⟨A1, hA1, B1, hB1, rfl⟩ _ ⟨A2, hA2, B2, hB2, rfl⟩ _
      exact ⟨A1 ∩ A2, (isSetAlgebra_generateSetAlgebra.inter_mem hA1 hA2),
        B1 ∩ B2, (isSetAlgebra_generateSetAlgebra.inter_mem hB1 hB2), Set.prod_inter_prod⟩
    have : Countable (generateSetAlgebra C₁) :=
      (countable_generateSetAlgebra (countable_countableGeneratingSet.insert Set.univ)).to_subtype
    have hall_rect : ∀ᵐ xs ∂P.map (prefixTuple X n),
        ∀ (A : generateSetAlgebra C₁) (B : generateSetAlgebra C₁),
          κ1 xs (A.1 ×ˢ B.1) = κ2 xs (A.1 ×ˢ B.1) := by
      rw [ae_all_iff]
      intro A
      rw [ae_all_iff]
      intro B
      have hAm : MeasurableSet A.1 := by
        change MeasurableSet[(inferInstance : MeasurableSpace 𝕏)] A.1
        rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
        exact MeasurableSpace.measurableSet_generateFrom A.2
      have hBm : MeasurableSet B.1 := by
        change MeasurableSet[(inferInstance : MeasurableSpace 𝕏)] B.1
        rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
        exact MeasurableSpace.measurableSet_generateFrom B.2
      exact hrect_ae A.1 B.1 hAm hBm
    filter_upwards [hall_rect] with xs hxs
    refine ext_of_generate_finite _ hgen_rect.symm hπ ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hxs ⟨A, hA⟩ ⟨B, hB⟩
    · simp [measure_univ]

/-- **Fortini–Ladelli–Regazzini predictive characterization of exchangeability**
(conditional-expectation / predictive-distribution form): a sequence $X : \mathbb{N} \to \Omega \to
\mathbb{X}$ taking values in a standard Borel space $\mathbb{X}$ is exchangeable on $(\Omega, P)$
if and only if
1. $(X_0, X_1) \sim (X_1, X_0)$,
2. for every $n \ge 1$ and every measurable rectangle $A \times B \subseteq \mathbb{X}^2$,
   $P(X_n \in A, X_{n+1} \in B \mid X_0, \dots, X_{n-1}) =
   P(X_n \in B, X_{n+1} \in A \mid X_0, \dots, X_{n-1})$ $P$-almost surely, and
3. for every $n \ge 1$ and every permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, the
   one-step conditional distribution satisfies `condDistrib (X n) (prefixTuple X n) P (x ∘ σ) =`
   `condDistrib (X n) (prefixTuple X n) P x` for `prefixLaw P X n`-almost every $x$. -/
theorem exchangeable_iff_predictive_characterization [StandardBorelSpace 𝕏] [Nonempty 𝕏]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝕏} (hX : ∀ n, Measurable (X n)) :
    TauCeti.Probability.Exchangeable P X ↔
      P.map (fun ω ↦ (X 0 ω, X 1 ω)) = P.map (fun ω ↦ (X 1 ω, X 0 ω)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ A B : Set 𝕏, MeasurableSet A → MeasurableSet B →
        P⟦(fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (A ×ˢ B) | prefixSigma X n⟧ =ᵐ[P]
          P⟦(fun ω ↦ (X (n + 1) ω, X n ω)) ⁻¹' (A ×ˢ B) | prefixSigma X n⟧) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ σ : Equiv.Perm (Fin n),
        ∀ᵐ xs ∂TauCeti.Probability.prefixLaw P X n,
          condDistrib (X n) (prefixTuple X n) P (xs ∘ σ) =
            condDistrib (X n) (prefixTuple X n) P xs) := by
  rw [exchangeable_iff_predictive_condDistrib hX]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact forall₂_congr fun n _ ↦ condDistrib_pair_eq_swap_iff_condExp_rect hX n

/-- For an MVPS, permuting the $n$-prefix coordinates preserves the conditional distribution
kernel `mvpsPredictiveKernel θ ν R n`, yielding
`HasCondDistrib (X n) (fun ω ↦ prefixTuple X n ω ∘ σ) (mvpsPredictiveKernel θ ν R n) P`. -/
theorem IsMVPS.hasCondDistrib_comp_perm [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    HasCondDistrib (X n) (fun ω ↦ prefixTuple X n ω ∘ σ)
      (mvpsPredictiveKernel θ ν R n) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
    h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν n
  have hcomap : (mvpsPredictiveKernel θ ν R n).comap (fun xs : Fin n → 𝕏 ↦ xs ∘ σ)
      (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)) =
      mvpsPredictiveKernel θ ν R n := by
    ext xs B _
    rw [Kernel.comap_apply, mvpsPredictiveKernel_comp_perm]
  have hcd' : HasCondDistrib (X n) (prefixTuple X n)
      ((mvpsPredictiveKernel θ ν R n).comap (fun xs : Fin n → 𝕏 ↦ xs ∘ σ)
        (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))) P := by
    rw [hcomap]
    exact h.hasCondDistrib n
  exact hcd'.comp_right (hf := Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))

/-- **Predictive characterization of exchangeability for MVPSs**: an $\mathrm{MVPS}(\theta, \nu, R)$
on a standard Borel space $\mathbb{X}$ is exchangeable if and only if $(X_0, X_1) \sim (X_1, X_0)$
and for every $n \ge 1$ the two-step ahead conditional distribution given $(X_0, \dots, X_{n-1})$
is symmetric in $(X_n, X_{n+1})$. -/
theorem IsMVPS.exchangeable_iff_twoStep_symm [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) :
    have : Nonempty 𝕏 := h.nonempty_state
    have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
    TauCeti.Probability.Exchangeable P X ↔
      P.map (fun ω ↦ (X 0 ω, X 1 ω)) = P.map (fun ω ↦ (X 1 ω, X 0 ω)) ∧
      ∀ (n : ℕ), 1 ≤ n →
        condDistrib (fun ω ↦ (X n ω, X (n + 1) ω)) (prefixTuple X n) P =ᵐ[P.map (prefixTuple X n)]
          condDistrib (fun ω ↦ (X (n + 1) ω, X n ω)) (prefixTuple X n) P := by
  have : Nonempty 𝕏 := h.nonempty_state
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  constructor
  · intro hexch
    exact ((exchangeable_iff_predictive_condDistrib h.measurable_coord).mp hexch).imp_right And.left
  · rintro ⟨hpair, htwo⟩
    refine TauCeti.Probability.Exchangeable.of_forall_adjacent_swap
      (fun i ↦ (h.measurable_coord i).aemeasurable) fun n i ↦ ?_
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      by_cases hi_last : i = Fin.last n
      · subst hi_last
        rcases n with _ | n
        · exact (map_pair_eq_swap_iff_blockLaw_swap h.measurable_coord).mp hpair
        · have hswap_eq :
              (fun j : Fin (n + 2 + 1) ↦
                (Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 1)).succ j).val) =
              (fun j : Fin (n + 2 + 1) ↦
                (Equiv.swap (⟨n + 1, by omega⟩ : Fin (n + 2 + 1))
                  (⟨n + 2, by omega⟩ : Fin (n + 2 + 1)) j).val) := rfl
          rw [hswap_eq]
          exact (condDistrib_pair_eq_swap_iff_blockLaw_swap h.measurable_coord (n + 1)).mp
            (htwo (n + 1) (Nat.le_add_left 1 n))
      · have hi_lt : i.1 < n := by
          have := i.isLt
          have hne : i.1 ≠ n := fun heq ↦ hi_last (Fin.ext heq)
          omega
        let i' : Fin n := ⟨i.1, hi_lt⟩
        have hexch_n1 : TauCeti.Probability.ExchangeableAt P X (n + 1) :=
          TauCeti.Probability.ExchangeableAt.of_forall_adjacent_swap
            (fun k ↦ (h.measurable_coord k.val).aemeasurable) ih
        let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i'.castSucc i'.succ
        have hf_meas : Measurable (fun xs : Fin (n + 1) → 𝕏 ↦ xs ∘ σ) :=
          Measurable.of_eval fun k ↦ measurable_pi_apply (σ k)
        have hperm_map : P.map (fun ω ↦ prefixTuple X (n + 1) ω ∘ σ) =
            P.map (prefixTuple X (n + 1)) := by
          have hex := hexch_n1.permute σ
          have hcomp : (fun ω ↦ prefixTuple X (n + 1) ω ∘ σ) =
              fun ω (k : Fin (n + 1)) ↦ X (σ k).val ω := by
            ext ω k; simp [prefixTuple_apply]
          rw [hcomp]
          simpa [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
            prefixTuple_def] using hex
        have hcomp_prod :
            P.map (fun ω ↦ (prefixTuple X (n + 1) ω, X (n + 1) ω)) =
              P.map (fun ω ↦ (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω)) := by
          rw [(h.hasCondDistrib (n + 1)).map_eq,
            (h.hasCondDistrib_comp_perm (n + 1) σ).map_eq, hperm_map]
        let e := prodSnocEquiv 𝕏 (n + 1)
        have he1 : (e : ((Fin (n + 1) → 𝕏) × 𝕏) → (Fin (n + 2) → 𝕏)) ∘
            (fun ω ↦ (prefixTuple X (n + 1) ω, X (n + 1) ω)) =
            fun ω (j : Fin (n + 2)) ↦ X j.val ω := by
          ext ω j
          refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [e, prefixTuple_apply]
        have he2 : (e : ((Fin (n + 1) → 𝕏) × 𝕏) → (Fin (n + 2) → 𝕏)) ∘
            (fun ω ↦ (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω)) =
            fun ω (j : Fin (n + 2)) ↦ X (Equiv.swap i.castSucc i.succ j).val ω := by
          ext ω j
          refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · have hne1 : i.castSucc ≠ Fin.last (n + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last i)
            have hne2 : i.succ ≠ Fin.last (n + 1) := by
              intro heq
              have hv := congrArg Fin.val heq
              simp only [Fin.val_succ, Fin.val_last] at hv
              omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm]
            simp [e]
          · change e (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω) k.castSucc = _
            simp only [e, prodSnocEquiv_apply, Fin.snoc_castSucc, Function.comp_apply,
              prefixTuple_apply]
            have hswap_cast : (Equiv.swap i.castSucc i.succ k.castSucc).val = (σ k).val := by
              dsimp only [σ]
              by_cases h1 : k = i'.castSucc
              · subst h1
                have h1' : (i'.castSucc : Fin (n + 1)).castSucc = i.castSucc := Fin.ext rfl
                rw [h1', Equiv.swap_apply_left, Equiv.swap_apply_left]
                rfl
              · by_cases h2 : k = i'.succ
                · subst h2
                  have h2' : (i'.succ : Fin (n + 1)).castSucc = i.succ := Fin.ext rfl
                  rw [h2', Equiv.swap_apply_right, Equiv.swap_apply_right]
                  rfl
                · have h1' : k.castSucc ≠ i.castSucc := fun heq ↦
                    h1 (Fin.ext (by simpa [i'] using congrArg Fin.val heq))
                  have h2' : k.castSucc ≠ i.succ := fun heq ↦
                    h2 (Fin.ext (by simpa [i'] using congrArg Fin.val heq))
                  rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
                  rfl
            rw [hswap_cast]
        have he2_map :
            P.map (fun ω (j : Fin (n + 2)) ↦ X (Equiv.swap i.castSucc i.succ j).val ω) =
              (P.map (fun ω ↦ (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω))).map e := by
          have hm_pair : Measurable fun ω ↦ (prefixTuple X (n + 1) ω ∘ σ, X (n + 1) ω) :=
            (hf_meas.comp (h.measurable_prefixTuple (n + 1))).prodMk (h.measurable_coord (n + 1))
          rw [Measure.map_map e.measurable hm_pair, he2]
        have he1_map :
            P.map (fun ω (j : Fin (n + 2)) ↦ X j.val ω) =
              (P.map (fun ω ↦ (prefixTuple X (n + 1) ω, X (n + 1) ω))).map e := by
          rw [Measure.map_map e.measurable
            ((h.measurable_prefixTuple (n + 1)).prodMk (h.measurable_coord (n + 1))), he1]
        rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
          TauCeti.Probability.blockLaw_def, he1_map, he2_map, hcomp_prod]

end PredictiveCharacterization

/-! ### 2. I.I.D. Characterization of MVPSs -/

section IIDCharacterization

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

private lemma pi_one_map_eq_map_zero {P : Measure Ω} {X : ℕ → Ω → 𝕏}
    (hX : ∀ n, Measurable (X n)) :
    (TauCeti.Probability.prefixLaw P X 1).map (fun xs : Fin 1 → 𝕏 ↦ xs 0) = P.map (X 0) := by
  rw [← map_prefixTuple_eq_prefixLaw,
    Measure.map_map (measurable_pi_apply 0) (measurable_prefixTuple hX 1)]
  congr 1
  ext ω
  exact prefixTuple_apply X 1 ω 0

private lemma mvpsPredictiveKernel_one_apply {θ : ℝ} (ν : Measure 𝕏) (R : Kernel 𝕏 𝕏)
    (x : 𝕏) (B : Set 𝕏) :
    mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) B =
      (ENNReal.ofReal θ * ν Set.univ + R x Set.univ)⁻¹ * (ENNReal.ofReal θ * ν B + R x B) := by
  simp [mvpsPredictiveKernel_apply]

/-- Real-valued formula for the one-step MVPS predictive kernel `mvpsPredictiveKernel θ ν R 1`. -/
lemma mvpsPredictiveKernel_one_real_apply {θ : ℝ} (hθ : 0 < θ) (ν : Measure 𝕏)
    [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : ∀ x, IsFiniteMeasure (R x))
    (x : 𝕏) (B : Set 𝕏) :
    (mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x)).real B =
      (θ * ν.real B + (R x).real B) / (θ + (R x).real Set.univ) := by
  rw [mvpsPredictiveKernel_real_apply hθ ν hR 1 (fun _ ↦ x) B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
    one_mul]

/-- Rectangle probability formula for the initial pair $(X_0, X_1)$ of an MVPS. -/
lemma prefixLaw_two_prod_apply {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    [StandardBorelSpace 𝕏] (h : IsMVPS P X θ ν R) {A B : Set 𝕏}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.map (fun ω ↦ (X 0 ω, X 1 ω)) (A ×ˢ B) =
      ∫⁻ x in A, mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) B ∂ν := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R 1) :=
    h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν 1
  let e : ((Fin 1 → 𝕏) × 𝕏) ≃ᵐ (𝕏 × 𝕏) :=
    { toFun := fun p ↦ (p.1 0, p.2)
      invFun := fun q ↦ (fun _ ↦ q.1, q.2)
      left_inv := fun ⟨xs, y⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl) rfl
      right_inv := fun ⟨x, y⟩ ↦ rfl
      measurable_toFun :=
        ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst).prodMk measurable_snd
      measurable_invFun := (Measurable.of_eval fun _ ↦ measurable_fst).prodMk measurable_snd }
  have he_comp : (e : ((Fin 1 → 𝕏) × 𝕏) → (𝕏 × 𝕏)) ∘
      (fun ω ↦ (prefixTuple X 1 ω, X 1 ω)) = fun ω ↦ (X 0 ω, X 1 ω) :=
    funext fun ω ↦ Prod.ext (prefixTuple_apply X 1 ω 0) rfl
  have he_pre : e ⁻¹' (A ×ˢ B) = ((fun xs : Fin 1 → 𝕏 ↦ xs 0) ⁻¹' A) ×ˢ B := rfl
  have hm_pair : Measurable fun ω ↦ (prefixTuple X 1 ω, X 1 ω) :=
    (h.measurable_prefixTuple 1).prodMk (h.measurable_coord 1)
  rw [← he_comp, ← Measure.map_map e.measurable hm_pair,
    Measure.map_apply e.measurable (hA.prod hB),
    he_pre, (h.hasCondDistrib 1).map_eq, Measure.compProd_apply_prod
      ((measurable_pi_apply (0 : Fin 1)) hA) hB]
  let g : (Fin 1 → 𝕏) → 𝕏 := fun xs ↦ xs 0
  have hg : Measurable g := measurable_pi_apply 0
  have h1_map : (P.map (prefixTuple X 1)).map g = ν := by
    rw [map_prefixTuple_eq_prefixLaw, pi_one_map_eq_map_zero h.measurable_coord,
      h.hasLaw_zero.map_eq]
  have hkernel_eq : ∀ xs : Fin 1 → 𝕏,
      mvpsPredictiveKernel θ ν R 1 xs B = mvpsPredictiveKernel θ ν R 1 (fun _ ↦ g xs) B := by
    intro xs
    have hxs : xs = fun _ : Fin 1 ↦ g xs := funext fun i ↦ by fin_cases i; rfl
    conv_lhs => rw [hxs]
  have hpre_eq : g ⁻¹' A = ((fun xs : Fin 1 → 𝕏 ↦ xs 0) ⁻¹' A) := rfl
  have hm_f : Measurable (fun x : 𝕏 ↦ mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) B) :=
    (Kernel.measurable_coe (mvpsPredictiveKernel θ ν R 1) hB).comp
      (Measurable.of_eval fun _ ↦ measurable_id)
  rw [← hpre_eq, lintegral_congr_ae (Eventually.of_forall hkernel_eq),
    ← setLIntegral_map hA hm_f hg, h1_map]

/-- If the normalized replacement kernel `normalizeKernel R` agrees $\nu$-almost everywhere with
$\nu$, then for every $n \in \mathbb{N}$ we have `prefixLaw P X n = Measure.pi (fun _ : Fin n ↦ ν)`
and `mvpsPredictiveKernel θ ν R n xs = ν` for `prefixLaw P X n`-almost every $xs$. -/
private lemma IsMVPS.prefixLaw_eq_pi_and_kernel_ae_eq [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hRν : ∀ᵐ x ∂ν, normalizeKernel R x = ν) (n : ℕ) :
    TauCeti.Probability.prefixLaw P X n = Measure.pi (fun _ : Fin n ↦ ν) ∧
      ∀ᵐ xs ∂TauCeti.Probability.prefixLaw P X n, mvpsPredictiveKernel θ ν R n xs = ν := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hkernel : ∀ (k : ℕ),
      TauCeti.Probability.prefixLaw P X k = Measure.pi (fun _ : Fin k ↦ ν) →
      ∀ᵐ xs ∂TauCeti.Probability.prefixLaw P X k, mvpsPredictiveKernel θ ν R k xs = ν := by
    intro k hk_pi
    have hae_coord : ∀ i : Fin k, ∀ᵐ xs ∂TauCeti.Probability.prefixLaw P X k,
        normalizeKernel R (xs i) = ν := by
      intro i
      have hmarg : (TauCeti.Probability.prefixLaw P X k).map (fun xs : Fin k → 𝕏 ↦ xs i) = ν := by
        rw [hk_pi]
        exact (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ ν) i).map_eq
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (by rwa [hmarg])
    have hae_all : ∀ᵐ xs ∂TauCeti.Probability.prefixLaw P X k,
        ∀ i : Fin k, normalizeKernel R (xs i) = ν := ae_all_iff.mpr hae_coord
    filter_upwards [hae_all] with xs hxs
    ext B _
    have hsum : (∑ i : Fin k, R (xs i) B) = (∑ i : Fin k, R (xs i) Set.univ) * ν B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsmul := h.isReplacementKernel.smul_normalizeKernel (xs i)
      have hi := congrArg (fun μ : Measure 𝕏 ↦ μ B) hsmul
      simpa [hxs i] using hi.symm
    have hsum_univ :
        (mvpsUrnMeasure θ ν R xs Set.univ) =
          ENNReal.ofReal θ + ∑ i : Fin k, R (xs i) Set.univ := by
      simp [mvpsUrnMeasure_apply, measure_univ]
    have hne0 : ENNReal.ofReal θ + ∑ i : Fin k, R (xs i) Set.univ ≠ 0 := by
      simpa [hsum_univ] using mvpsUrnMeasure_univ_ne_zero h.theta_pos ν R xs
    have hne_top : ENNReal.ofReal θ + ∑ i : Fin k, R (xs i) Set.univ ≠ ∞ := by
      simpa [hsum_univ] using
        mvpsUrnMeasure_univ_ne_top θ ν h.isReplacementKernel.isFiniteMeasure xs
    rw [mvpsPredictiveKernel_apply, measure_univ, mul_one, hsum, ← add_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel hne0 hne_top, one_mul]
  induction n with
  | zero =>
    have h0 : TauCeti.Probability.prefixLaw P X 0 = Measure.pi (fun _ : Fin 0 ↦ ν) := by
      rw [h.prefixLaw_zero]
      exact (Measure.pi_eq fun s _ ↦ by
        simp [Subsingleton.elim (Fin.elim0 : Fin 0 → 𝕏) default]).symm
    exact ⟨h0, hkernel 0 h0⟩
  | succ n ih =>
    have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
      h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν n
    have hcomp_eq :
        TauCeti.Probability.prefixLaw P X n ⊗ₘ mvpsPredictiveKernel θ ν R n =
          (Measure.pi (fun _ : Fin n ↦ ν)).prod ν := by
      have hk_ae : mvpsPredictiveKernel θ ν R n =ᵐ[TauCeti.Probability.prefixLaw P X n]
          Kernel.const (Fin n → 𝕏) ν := ih.2
      rw [Measure.compProd_congr hk_ae, Measure.compProd_const, ih.1]
    have hsucc : TauCeti.Probability.prefixLaw P X (n + 1) =
        Measure.pi (fun _ : Fin (n + 1) ↦ ν) := by
      rw [h.prefixLaw_succ n, hcomp_eq]
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply (prodSnocEquiv 𝕏 n).measurable (MeasurableSet.univ_pi hs)]
      have hpre : prodSnocEquiv 𝕏 n ⁻¹' (Set.univ.pi s) =
          (Set.univ.pi (fun i : Fin n ↦ s i.castSucc)) ×ˢ s (Fin.last n) := by
        ext ⟨xs, x⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          prodSnocEquiv_apply, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc, mul_comm]
    exact ⟨hsucc, hkernel (n + 1) hsucc⟩

/-- If `normalizeKernel R` agrees $\nu$-almost everywhere with $\nu$, then $X$ is i.i.d. with
marginal law $\nu$ under $P$. -/
theorem IsMVPS.iIndepFun_and_map_eq_of_normalizeKernel_ae_eq [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hRν : ∀ᵐ x ∂ν, normalizeKernel R x = ν) :
    iIndepFun X P ∧ ∀ n, P.map (X n) = ν := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hpi : ∀ n, TauCeti.Probability.prefixLaw P X n = Measure.pi (fun _ : Fin n ↦ ν) :=
    fun n ↦ (h.prefixLaw_eq_pi_and_kernel_ae_eq hRν n).1
  have hmarg : ∀ n, P.map (X n) = ν := by
    intro n
    have heval : P.map (X n) =
        (TauCeti.Probability.prefixLaw P X (n + 1)).map
          (fun xs : Fin (n + 1) → 𝕏 ↦ xs (Fin.last n)) := by
      rw [← map_prefixTuple_eq_prefixLaw, Measure.map_map
        (measurable_pi_apply (Fin.last n)) (h.measurable_prefixTuple (n + 1))]
      congr 1
      ext ω
      exact (prefixTuple_apply X (n + 1) ω (Fin.last n)).symm
    rw [heval, hpi (n + 1)]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) (Fin.last n)).map_eq
  refine ⟨?_, hmarg⟩
  rw [iIndepFun_iff_finset]
  intro s
  let N : ℕ := s.sup id + 1
  have hlt : ∀ j : s, j.1 < N := fun j ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) j.2)
  let π : (Fin N → 𝕏) → (s → 𝕏) := fun xs j ↦ xs ⟨j.1, hlt j⟩
  have hπ_meas : Measurable π :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (⟨j.1, hlt j⟩ : Fin N)
  have hcomp : π ∘ prefixTuple X N = fun ω (j : s) ↦ X j.1 ω := by
    ext ω j; simp [π, prefixTuple_apply]
  have hs_law : P.map (fun ω (j : s) ↦ X j.1 ω) = Measure.pi (fun j : s ↦ P.map (X j.1)) := by
    rw [← hcomp, ← Measure.map_map hπ_meas (h.measurable_prefixTuple N),
      map_prefixTuple_eq_prefixLaw, hpi N]
    refine (Measure.pi_eq fun E hE ↦ ?_).symm
    rw [Measure.map_apply hπ_meas (MeasurableSet.univ_pi hE)]
    let E' : Fin N → Set 𝕏 := fun i ↦ if hi : i.1 ∈ s then E ⟨i.1, hi⟩ else Set.univ
    have hpre : π ⁻¹' (Set.univ.pi E) = Set.univ.pi E' := by
      ext xs
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, π, E']
      constructor
      · intro hx i
        split_ifs with hi
        · exact hx ⟨i.1, hi⟩
        · trivial
      · intro hx j
        have := hx ⟨j.1, hlt j⟩
        simpa [j.2] using this
    rw [hpre, Measure.pi_pi]
    have hprod_eq : (∏ i : Fin N, ν (E' i)) = ∏ j : s, ν (E j) := by
      let emb : s → Fin N := fun j ↦ ⟨j.1, hlt j⟩
      have hemb_inj : Function.Injective emb := fun a b h ↦ Subtype.ext (congrArg Fin.val h)
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image emb)) ?_,
        Finset.prod_image (fun a _ b _ h ↦ hemb_inj h)]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [emb, E', j.2]
      · intro i _ hi_not
        have hi_notin : i.1 ∉ s := fun hmem ↦
          hi_not (Finset.mem_image.mpr ⟨⟨i.1, hmem⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [E', hi_notin, measure_univ]
    rw [hprod_eq]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hmarg j.1]
  change iIndepFun (fun j : s ↦ X j.1) P
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j : s ↦ (h.measurable_coord j.1).aemeasurable)]
  exact hs_law

/-- **I.I.D. characterization of MVPSs**: an $\mathrm{MVPS}(\theta, \nu, R)$ on a
standard Borel space $\mathbb{X}$ is i.i.d. (`iIndepFun X P ∧ ∀ m n, IdentDistrib (X m) (X n) P P`,
equivalently `iIndepFun X P ∧ ∀ n, P.map (X n) = ν`) if and only if
`normalizeKernel R x = ν` for $\nu$-almost every $x \in \mathbb{X}$. -/
theorem IsMVPS.iIndepFun_and_map_eq_iff [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) :
    (iIndepFun X P ∧ ∀ n, P.map (X n) = ν) ↔ ∀ᵐ x ∂ν, normalizeKernel R x = ν := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : Nonempty 𝕏 := h.nonempty_state
  constructor
  · rintro ⟨hindep, hmap⟩
    have h01 : P.map (fun ω ↦ (X 0 ω, X 1 ω)) = ν.prod ν := by
      have hind01 := hindep.indepFun (show (0 : ℕ) ≠ 1 by decide)
      rw [indepFun_iff_map_prod_eq_prod_map_map (h.measurable_coord 0).aemeasurable
        (h.measurable_coord 1).aemeasurable] at hind01
      rw [hind01, hmap 0, hmap 1]
    have hset_eq : ∀ B : Set 𝕏, MeasurableSet B →
        ∀ᵐ x ∂ν, mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) B = ν B := by
      intro B hB
      have hlint_eq : ∀ A : Set 𝕏, MeasurableSet A →
          ∫⁻ x in A, mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) B ∂ν =
            ∫⁻ _ in A, ν B ∂ν := by
        intro A hA
        have h1 := prefixLaw_two_prod_apply h hA hB
        rw [h01, Measure.prod_prod] at h1
        rw [← h1, setLIntegral_const, mul_comm]
      have hm_lhs : Measurable fun x : 𝕏 ↦
          mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) B :=
        (Kernel.measurable_coe (mvpsPredictiveKernel θ ν R 1) hB).comp
          (Measurable.of_eval fun _ ↦ measurable_id)
      exact ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm_lhs measurable_const
        fun A hA _ ↦ hlint_eq A hA
    let C₁ : Set (Set 𝕏) := insert Set.univ (countableGeneratingSet 𝕏)
    have hC₁_meas : ∀ B ∈ C₁, MeasurableSet B := by
      rintro B (rfl | hB)
      · exact MeasurableSet.univ
      · exact measurableSet_countableGeneratingSet hB
    have hC₁_gen : MeasurableSpace.generateFrom C₁ = (inferInstance : MeasurableSpace 𝕏) := by
      refine le_antisymm (MeasurableSpace.generateFrom_le hC₁_meas) ?_
      rw [← generateFrom_countableGeneratingSet (α := 𝕏)]
      exact MeasurableSpace.generateFrom_mono (Set.subset_insert Set.univ _)
    have : Countable (generateSetAlgebra C₁) :=
      (countable_generateSetAlgebra (countable_countableGeneratingSet.insert Set.univ)).to_subtype
    have hall_B : ∀ᵐ x ∂ν, ∀ B : generateSetAlgebra C₁,
        mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) B.1 = ν B.1 := by
      rw [ae_all_iff]
      intro B
      have hBm : MeasurableSet B.1 := by
        change MeasurableSet[(inferInstance : MeasurableSpace 𝕏)] B.1
        rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
        exact MeasurableSpace.measurableSet_generateFrom B.2
      exact hset_eq B.1 hBm
    have : IsMarkovKernel (mvpsPredictiveKernel θ ν R 1) :=
      h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν 1
    filter_upwards [hall_B] with x hxB
    have hπ : IsPiSystem (generateSetAlgebra C₁) :=
      fun _ h1 _ h2 _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem h1 h2
    have hpred_eq : mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) = ν := by
      refine ext_of_generate_finite (generateSetAlgebra C₁)
        (by rw [generateFrom_generateSetAlgebra_eq (𝒜 := C₁), hC₁_gen]) hπ ?_ ?_
      · intro B hB
        exact hxB ⟨B, hB⟩
      · simp [measure_univ]
    ext B hB
    have hreal : (mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x)).real B = ν.real B := by
      simp [measureReal_def, hpred_eq]
    rw [mvpsPredictiveKernel_one_real_apply h.theta_pos ν
      h.isReplacementKernel.isFiniteMeasure x B] at hreal
    have hden : 0 < θ + (R x).real Set.univ := by
      have := h.isReplacementKernel.measureReal_univ_pos x
      linarith [h.theta_pos]
    rw [div_eq_iff hden.ne'] at hreal
    have hR_real : (R x).real B = ν.real B * (R x).real Set.univ := by linarith
    have hnorm_real : (normalizeKernel R x).real B = ν.real B := by
      rw [normalizeKernel_real_apply, hR_real,
        mul_div_cancel_right₀ _ (h.isReplacementKernel.measureReal_univ_ne_zero x)]
    have : IsMarkovKernel (normalizeKernel R) :=
      h.isReplacementKernel.isMarkovKernel_normalizeKernel
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top (normalizeKernel R x) B)
        (measure_ne_top ν B)] at hnorm_real
  · exact h.iIndepFun_and_map_eq_of_normalizeKernel_ae_eq

/-- **I.I.D. characterization of MVPSs (`IdentDistrib` form)**: an
$\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ is i.i.d.
(`iIndepFun X P ∧ ∀ m n, IdentDistrib (X m) (X n) P P`) if and only if
`normalizeKernel R x = ν` for $\nu$-almost every $x \in \mathbb{X}$. -/
theorem IsMVPS.iIndepFun_and_identDistrib_iff [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) :
    (iIndepFun X P ∧ ∀ m n, IdentDistrib (X m) (X n) P P) ↔
      ∀ᵐ x ∂ν, normalizeKernel R x = ν := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  rw [← h.iIndepFun_and_map_eq_iff]
  refine and_congr_right fun _ ↦ ⟨fun hid n ↦ ?_, fun hmap m n ↦ ?_⟩
  · exact (hid n 0).map_eq.trans h.hasLaw_zero.map_eq
  · exact ⟨(h.measurable_coord m).aemeasurable, (h.measurable_coord n).aemeasurable,
      (hmap m).trans (hmap n).symm⟩

/-- **I.I.D. characterization of MVPSs (real-valued ratio form)**: an
$\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ is i.i.d. if and only if
for $\nu$-almost every $x$, $(R_x(B))_{\mathbb{R}} / (R_x(\mathbb{X}))_{\mathbb{R}} =
\nu_{\mathbb{R}}(B)$ for every measurable $B \subseteq \mathbb{X}$. -/
theorem IsMVPS.iIndepFun_and_identDistrib_iff_real [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) :
    (iIndepFun X P ∧ ∀ m n, IdentDistrib (X m) (X n) P P) ↔
      ∀ᵐ x ∂ν, ∀ B : Set 𝕏, MeasurableSet B →
        (R x).real B / (R x).real Set.univ = ν.real B := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : IsMarkovKernel (normalizeKernel R) := h.isReplacementKernel.isMarkovKernel_normalizeKernel
  rw [h.iIndepFun_and_identDistrib_iff]
  constructor
  · intro hae
    filter_upwards [hae] with x hx B _
    rw [← normalizeKernel_real_apply, hx]
  · intro hae
    filter_upwards [hae] with x hx
    ext B hB
    have hreal := hx B hB
    rw [← normalizeKernel_real_apply, measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top (normalizeKernel R x) B)
        (measure_ne_top ν B)] at hreal
    exact hreal

end IIDCharacterization

end Papers.arxiv_2305_10083
