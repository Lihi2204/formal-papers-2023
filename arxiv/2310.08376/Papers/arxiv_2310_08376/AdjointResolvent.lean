module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v2), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.SimplexResolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backward Observable Series, Adjoint Formulation, and Adjoint Resolvent Expansion

This module formalizes Sections 2.3.3, 2.4.1, and Eq. (23) of Clemens Etl,
Mauro Ballicchia, Mihail Nedjalkov, and Josef Weinbub, *Wigner transport in linear electromagnetic
fields* (`arXiv:2310.08376v2`):

* Backward observable path integrands, stencil sums, phase-space integrals, and the full
  simplex-integrated backward observable resolvent term `bwObservableResolventTerm`,
  together with its Fubini derivation `wignerObservableTerm_bwWignerResolventTerm_eq` from
  `wignerObservableTerm` and `bwWignerResolventTerm`.
* Adjoint weak formulation:
  `wignerInitialTerm`, Liouville change of variables `integral_exp_mul_fw0_bwFlow_mul_eq`,
  `adjointObservableTerm`, `adjointObservableExpectation_eq_tsum`, and the phase-space shifted
  flow integral duality `integral_phaseShift_bwFlow_mul_eq`.
* Adjoint resolvent integrand `adjointResolventTimeIntegrand` and full simplex-integrated adjoint
  resolvent function `adjointResolventTermFn`, together with its one-step
  forward Fredholm integral recursion `adjointResolventTermFn_succ_eq_integral`.

## Main declarations

* `Papers.arxiv_2310_08376.bwWignerResolventTimeIntegrand_eq_sum_pathTerm`
* `Papers.arxiv_2310_08376.bwObservablePathIntegrand`,
  `Papers.arxiv_2310_08376.bwObservableStencilSum`,
  `Papers.arxiv_2310_08376.bwObservablePhaseSpaceIntegral`,
  `Papers.arxiv_2310_08376.bwObservableResolventTerm`,
  `Papers.arxiv_2310_08376.wignerObservableTerm_bwWignerResolventTerm_eq`
* `Papers.arxiv_2310_08376.wignerInitialTerm`,
  `Papers.arxiv_2310_08376.integral_exp_mul_fw0_bwFlow_mul_eq`,
  `Papers.arxiv_2310_08376.adjointObservableTerm`,
  `Papers.arxiv_2310_08376.integral_wignerInitialTerm_mul_eq_adjointObservableTerm_zero`,
  `Papers.arxiv_2310_08376.integral_wignerInitialTerm_mul_eq_adjointObservableTerm_succ`,
  `Papers.arxiv_2310_08376.adjointObservableExpectation_eq_tsum`,
  `Papers.arxiv_2310_08376.integral_phaseShift_bwFlow_mul_eq`
* `Papers.arxiv_2310_08376.adjointResolventTimeIntegrand`,
  `Papers.arxiv_2310_08376.adjointResolventTermFn`,
  `Papers.arxiv_2310_08376.adjointResolventTermFn_one`,
  `Papers.arxiv_2310_08376.adjointResolventTermFn_succ_eq_integral`

## Source correspondence

* Section 2.3.3 (`\label{An}`, lines 520–530 of `arXiv:2310.08376v2`).
* Section 2.4.1 (`\label{adjointProblem1}`, lines 535–586).
* Section 2.4.3 (`\label{eq:gn}`, lines 601–620).

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2310_08376

section ContinuityAndSimplexHelpers

private lemma mem_bwSimplex_cons_iff_local {n : ℕ} {a b t₁ : ℝ} {τ : Fin n → ℝ} :
    Fin.cons t₁ τ ∈ bwSimplex (n + 1) a b ↔ t₁ ∈ Set.Ioo a b ∧ τ ∈ bwSimplex n a t₁ := by
  simp only [mem_bwSimplex_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hbd, hanti⟩
    refine ⟨hbd 0, ⟨fun k ↦ ⟨(hbd k.succ).1, ?_⟩, fun i j hij ↦ ?_⟩⟩
    · simpa using hanti (Fin.lt_def.mpr (by simp : (0 : Fin (n + 1)).1 < k.succ.1))
    · simpa using hanti (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨⟨hat, htb⟩, ⟨hτbd, hτanti⟩⟩
    refine ⟨fun k ↦ Fin.cases ⟨hat, htb⟩ (fun j ↦ ⟨(hτbd j).1, (hτbd j).2.trans htb⟩) k, ?_⟩
    intro i j hij
    refine Fin.cases (fun j' h ↦ ?_) (fun i' j' h ↦ ?_) i j hij
    · cases j' using Fin.cases with
      | zero => exact (lt_irrefl 0 h).elim
      | succ k => simpa using (hτbd k).2
    · cases j' using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ h).elim
      | succ k => simpa using hτanti (Fin.succ_lt_succ_iff.mp h)

private lemma mem_fwSimplex_cons_iff_local {n : ℕ} {a b s₁ : ℝ} {σ : Fin n → ℝ} :
    Fin.cons s₁ σ ∈ fwSimplex (n + 1) a b ↔ s₁ ∈ Set.Ioo a b ∧ σ ∈ fwSimplex n s₁ b := by
  simp only [mem_fwSimplex_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hbd, hmono⟩
    refine ⟨hbd 0, ⟨fun k ↦ ⟨?_, (hbd k.succ).2⟩, fun i j hij ↦ ?_⟩⟩
    · simpa using hmono (Fin.lt_def.mpr (by simp : (0 : Fin (n + 1)).1 < k.succ.1))
    · simpa using hmono (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨⟨has, hsb⟩, ⟨hσbd, hσmono⟩⟩
    refine ⟨fun k ↦ Fin.cases ⟨has, hsb⟩ (fun j ↦ ⟨has.trans (hσbd j).1, (hσbd j).2⟩) k, ?_⟩
    intro i j hij
    refine Fin.cases (fun j' h ↦ ?_) (fun i' j' h ↦ ?_) i j hij
    · cases j' using Fin.cases with
      | zero => exact (lt_irrefl 0 h).elim
      | succ k => simpa using (hσbd k).1
    · cases j' using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ h).elim
      | succ k => simpa using hσmono (Fin.succ_lt_succ_iff.mp h)

private lemma iteratedBwTimeIntegralFrom_eq_of_mem_bwSimplex :
    ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ} {a b : ℝ}, a ≤ b →
      (∀ t ∈ bwSimplex k a b, f t = g t) →
      iteratedBwTimeIntegralFrom k a b f = iteratedBwTimeIntegralFrom k a b g
  | 0, _, _, _, _, _, h => by
    rw [iteratedBwTimeIntegralFrom_zero, iteratedBwTimeIntegralFrom_zero]
    exact h Fin.elim0 (mem_bwSimplex_iff.mpr ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩)
  | m + 1, f, g, a, b, hab, h => by
    rw [iteratedBwTimeIntegralFrom_succ, iteratedBwTimeIntegralFrom_succ,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
    refine iteratedBwTimeIntegralFrom_eq_of_mem_bwSimplex m (f := fun τ ↦ f (Fin.cons t₁ τ))
      (g := fun τ ↦ g (Fin.cons t₁ τ)) ht₁.1.le fun τ hτ ↦ ?_
    exact h (Fin.cons t₁ τ) (mem_bwSimplex_cons_iff_local.mpr ⟨ht₁, hτ⟩)

private lemma iteratedFwTimeIntegralFrom_eq_of_mem_fwSimplex :
    ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ} {a b : ℝ}, a ≤ b →
      (∀ s ∈ fwSimplex k a b, f s = g s) →
      iteratedFwTimeIntegralFrom k a b f = iteratedFwTimeIntegralFrom k a b g
  | 0, _, _, _, _, _, h => by
    rw [iteratedFwTimeIntegralFrom_zero, iteratedFwTimeIntegralFrom_zero]
    exact h Fin.elim0 (mem_fwSimplex_iff.mpr ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩)
  | m + 1, f, g, a, b, hab, h => by
    rw [iteratedFwTimeIntegralFrom_succ, iteratedFwTimeIntegralFrom_succ,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s₁ hs₁ ↦ ?_
    refine iteratedFwTimeIntegralFrom_eq_of_mem_fwSimplex m (f := fun σ ↦ f (Fin.cons s₁ σ))
      (g := fun σ ↦ g (Fin.cons s₁ σ)) hs₁.2.le fun σ hσ ↦ ?_
    exact h (Fin.cons s₁ σ) (mem_fwSimplex_cons_iff_local.mpr ⟨hs₁, hσ⟩)

private lemma iteratedFwTimeIntegralFrom_const_mul :
    ∀ (k : ℕ) (a b c : ℝ) (g : (Fin k → ℝ) → ℝ),
      iteratedFwTimeIntegralFrom k a b (fun σ ↦ c * g σ) = c * iteratedFwTimeIntegralFrom k a b g
  | 0, _, _, _, _ => by simp
  | m + 1, a, b, c, g => by
    rw [iteratedFwTimeIntegralFrom_succ, iteratedFwTimeIntegralFrom_succ,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact iteratedFwTimeIntegralFrom_const_mul m u b c (fun σ ↦ g (Fin.cons u σ))

private lemma continuous_parametric_iteratedFwTimeIntegralFrom {X : Type*} [TopologicalSpace X]
    (b : ℝ) :
    ∀ (n : ℕ) {f : X → (Fin n → ℝ) → ℝ}, Continuous (Function.uncurry f) →
      Continuous (fun q : X × ℝ ↦ iteratedFwTimeIntegralFrom n q.2 b (f q.1))
  | 0, f, hf => by
    have heq : (fun q : X × ℝ ↦ iteratedFwTimeIntegralFrom 0 q.2 b (f q.1)) =
        fun q ↦ Function.uncurry f (q.1, Fin.elim0) := by
      ext q; simp [iteratedFwTimeIntegralFrom_zero]
    rw [heq]
    exact hf.comp (continuous_fst.prodMk continuous_const)
  | k + 1, f, hf => by
    let g : X → ℝ → ℝ := fun x s₁ ↦
      iteratedFwTimeIntegralFrom k s₁ b (fun σ ↦ f x (Fin.cons s₁ σ))
    let h : (X × ℝ) → (Fin k → ℝ) → ℝ := fun q σ ↦ f q.1 (Fin.cons q.2 σ)
    have hh : Continuous (Function.uncurry h) := by
      refine hf.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j ↦ ?_))
      cases j using Fin.cases with
      | zero => exact continuous_snd.comp continuous_fst
      | succ m => exact (continuous_apply m).comp continuous_snd
    have hg : Continuous (Function.uncurry g) := by
      have hrec := continuous_parametric_iteratedFwTimeIntegralFrom b k hh
      exact hrec.comp ((continuous_fst.prodMk continuous_snd).prodMk continuous_snd)
    have hint_diff : ∀ q : X × ℝ,
        iteratedFwTimeIntegralFrom (k + 1) q.2 b (f q.1) =
          ∫ s₁ in q.2..b, g q.1 s₁ := fun q ↦ by
      simp [iteratedFwTimeIntegralFrom_succ, g]
    simp_rw [hint_diff]
    have hneg : ∀ q : X × ℝ, (∫ s₁ in q.2..b, g q.1 s₁) = -(∫ s₁ in b..q.2, g q.1 s₁) :=
      fun q ↦ intervalIntegral.integral_symm b q.2
    simp_rw [hneg]
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := b) hg).neg

private lemma iteratedFwTimeIntegralFrom_finset_sum {ι : Type*} :
    ∀ (k : ℕ) (a b : ℝ) (s : Finset ι) (g : ι → (Fin k → ℝ) → ℝ),
      (∀ i ∈ s, Continuous (g i)) →
      iteratedFwTimeIntegralFrom k a b (fun σ ↦ ∑ i ∈ s, g i σ) =
        ∑ i ∈ s, iteratedFwTimeIntegralFrom k a b (g i)
  | 0, _, _, _, _, _ => by simp
  | m + 1, a, b, s, g, hg_cont => by
    rw [iteratedFwTimeIntegralFrom_succ]
    have hcongr : ∀ u ∈ uIcc a b,
        iteratedFwTimeIntegralFrom m u b (fun σ ↦ ∑ i ∈ s, g i (Fin.cons u σ)) =
          ∑ i ∈ s, iteratedFwTimeIntegralFrom m u b (fun σ ↦ g i (Fin.cons u σ)) := fun u _ ↦
      iteratedFwTimeIntegralFrom_finset_sum m u b s (fun i σ ↦ g i (Fin.cons u σ)) fun i hi ↦
        (hg_cont i hi).comp (continuous_pi fun j ↦ by
          cases j using Fin.cases with
          | zero => exact continuous_const
          | succ l => exact continuous_apply l)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
    · simp_rw [iteratedFwTimeIntegralFrom_succ]
    · intro i hi
      let h : ℝ → (Fin m → ℝ) → ℝ := fun u σ ↦ g i (Fin.cons u σ)
      have hh : Continuous (Function.uncurry h) := by
        refine (hg_cont i hi).comp (continuous_pi fun j ↦ ?_)
        cases j using Fin.cases with
        | zero => exact continuous_fst
        | succ l => exact (continuous_apply l).comp continuous_snd
      have hcont : Continuous (fun u : ℝ ↦ iteratedFwTimeIntegralFrom m u b (h u)) :=
        (continuous_parametric_iteratedFwTimeIntegralFrom b m hh).comp
          (continuous_id.prodMk continuous_id)
      exact hcont.intervalIntegrable a b

private lemma finCons_stencil_sum {n : ℕ} (g : (Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ℝ) :
    (∑ ij ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ stencilPairs), g ij) =
      ∑ ij₁ ∈ stencilPairs, ∑ ij' ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        g (Fin.cons ij₁ ij') := by
  let S_n := Fintype.piFinset (fun _ : Fin n ↦ stencilPairs)
  let e : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) ≃
      (Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    (Fin.consEquiv (fun _ : Fin (n + 1) ↦ (Fin 2 → ℤ) × (Fin 2 → ℤ)))
  have hmap : Fintype.piFinset (fun _ : Fin (n + 1) ↦ stencilPairs) =
      (stencilPairs ×ˢ S_n).map e.toEmbedding := by
    ext ij
    simp only [Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding, Fintype.mem_piFinset,
      S_n]
    constructor
    · intro h
      refine ⟨(ij 0, Fin.tail ij), ⟨h 0, fun k ↦ h k.succ⟩, ?_⟩
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ j => rfl
    · rintro ⟨⟨ij₁, ij'⟩, ⟨h₁, h'⟩, rfl⟩ k
      cases k using Fin.cases with
      | zero => exact h₁
      | succ j => exact h' j
  rw [hmap, Finset.sum_map, Finset.sum_product]
  rfl

private lemma continuous_singleScatterEquiv {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      singleScatterEquiv Φ ΔP ΔX q.1 i j q.2) := by
  have hback : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow q.1 0 q.2) :=
    hflow.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hshift : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      phaseShiftEquiv ΔP ΔX i j (Φ.flow q.1 0 q.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).1 a) := (continuous_apply a).comp (continuous_fst.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (i a : ℝ) * ΔP)))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_apply, phaseShift1D_apply]
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).2 a) := (continuous_apply a).comp (continuous_snd.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (j a : ℝ) * ΔX)))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_apply, phaseShift1D_apply]
  have hfin : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      Φ.flow 0 q.1 (phaseShiftEquiv ΔP ΔX i j (Φ.flow q.1 0 q.2))) :=
    hflow.comp (continuous_const.prodMk (continuous_fst.prodMk hshift))
  refine hfin.congr fun q ↦ (singleScatterEquiv_apply Φ ΔP ΔX q.1 i j q.2).symm

private lemma continuous_singleScatterEquiv_symm {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (singleScatterEquiv Φ ΔP ΔX q.1 i j).symm q.2) := by
  have hback : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow q.1 0 q.2) :=
    hflow.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hshift : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).1 a) := (continuous_apply a).comp (continuous_fst.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (i a : ℝ) * (-ΔP))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).2 a) := (continuous_apply a).comp (continuous_snd.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (j a : ℝ) * (-ΔX))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
  have hfin : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      Φ.flow 0 q.1 ((phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2))) :=
    hflow.comp (continuous_const.prodMk (continuous_fst.prodMk hshift))
  refine hfin.congr fun q ↦ (singleScatterEquiv_symm_apply Φ ΔP ΔX q.1 i j q.2).symm

private lemma continuous_bwScatterChainEquiv {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        bwScatterChainEquiv Φ ΔP ΔX q.2 ij q.1)
  | 0, _ => by
    refine continuous_fst.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_zero]
  | k + 1, ij => by
    have hprev := continuous_bwScatterChainEquiv hflow ΔP ΔX k (fun j ↦ ij (Fin.castSucc j))
    have hprev' : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        bwScatterChainEquiv Φ ΔP ΔX (fun j : Fin k ↦ q.2 (Fin.castSucc j))
          (fun j : Fin k ↦ ij (Fin.castSucc j)) q.1) :=
      hprev.comp (continuous_fst.prodMk (continuous_pi fun j ↦
        (continuous_apply (Fin.castSucc j)).comp continuous_snd))
    have htime : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        q.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    have hcomp := (continuous_singleScatterEquiv hflow ΔP ΔX
      (ij (Fin.last k)).1 (ij (Fin.last k)).2).comp (htime.prodMk hprev')
    refine hcomp.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_succ]

private noncomputable def fwChainLocal {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) :
    {k : ℕ} → (Fin k → ℝ) → (Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ)) →
      (((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
  | 0, _, _ => Equiv.refl _
  | k + 1, σ, pq =>
    (fwChainLocal Φ ΔP ΔX
      (fun l : Fin k ↦ σ (Fin.castSucc l)) (fun l : Fin k ↦ pq (Fin.castSucc l))).trans
      (singleScatterEquiv Φ ΔP ΔX (σ (Fin.last k)) (pq (Fin.last k)).1 (pq (Fin.last k)).2).symm

private lemma continuous_fwChainLocal {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (n : ℕ) (pq : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        fwChainLocal Φ ΔP ΔX q.2 pq q.1)
  | 0, _ => by
    refine continuous_fst.congr fun _ ↦ rfl
  | k + 1, pq => by
    have hprev := continuous_fwChainLocal hflow ΔP ΔX k (fun j ↦ pq (Fin.castSucc j))
    have hprev' : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        fwChainLocal Φ ΔP ΔX (fun j : Fin k ↦ q.2 (Fin.castSucc j))
          (fun j : Fin k ↦ pq (Fin.castSucc j)) q.1) :=
      hprev.comp (continuous_fst.prodMk (continuous_pi fun j ↦
        (continuous_apply (Fin.castSucc j)).comp continuous_snd))
    have htime : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        q.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    have hcomp := (continuous_singleScatterEquiv_symm hflow ΔP ΔX
      (pq (Fin.last k)).1 (pq (Fin.last k)).2).comp (htime.prodMk hprev')
    refine hcomp.congr fun _ ↦ rfl

private lemma continuous_bwScatterChainEquiv_symm {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        (bwScatterChainEquiv Φ ΔP ΔX q.2 ij).symm q.1)
  | 0, _ => by
    refine continuous_fst.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_zero]
  | k + 1, ij => by
    have hprev := continuous_bwScatterChainEquiv_symm hflow ΔP ΔX k (fun j ↦ ij (Fin.castSucc j))
    have ht : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        q.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    have hstep : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        (singleScatterEquiv Φ ΔP ΔX (q.2 (Fin.last k))
          (ij (Fin.last k)).1 (ij (Fin.last k)).2).symm q.1) :=
      (continuous_singleScatterEquiv_symm hflow ΔP ΔX
        (ij (Fin.last k)).1 (ij (Fin.last k)).2).comp (ht.prodMk continuous_fst)
    refine (hprev.comp (hstep.prodMk (continuous_pi fun j ↦
      (continuous_apply (Fin.castSucc j)).comp continuous_snd))).congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    rw [bwScatterChainEquiv_succ, Equiv.symm_trans_apply]

private lemma continuous_scatteredFlowEquiv_z_t {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1) := by
  have hinit : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      Φ.flow 0 T q.1) :=
    hflow.comp (continuous_const.prodMk (continuous_const.prodMk continuous_fst))
  have hcomp := (continuous_bwScatterChainEquiv hflow ΔP ΔX n ij).comp (hinit.prodMk continuous_snd)
  refine hcomp.congr fun q ↦ ?_
  dsimp only [Function.comp_def]
  rw [scatteredFlowEquiv_def, Equiv.trans_apply, Φ.flowEquiv_apply]

private lemma continuous_scatteredFlowEquiv_symm_z_t {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij).symm q.1) := by
  have hchain := continuous_bwScatterChainEquiv_symm hflow ΔP ΔX n ij
  have hfin : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX q.2 ij).symm q.1)) :=
    hflow.comp (continuous_const.prodMk (continuous_const.prodMk hchain))
  refine hfin.congr fun q ↦ ?_
  rw [scatteredFlowEquiv_def, Equiv.symm_trans_apply, Φ.flowEquiv_symm_apply]

private def measurableEquiv_scatteredFlowEquiv {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    {n : ℕ} (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toEquiv := scatteredFlowEquiv Φ ΔP ΔX T t ij
  measurable_toFun := (measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).measurable
  measurable_invFun := (measurePreserving_scatteredFlowEquiv_symm hΦ ΔP ΔX T t ij).measurable

private lemma integrable_comp_scatteredFlowEquiv {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    {n : ℕ} (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    {g : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hg : Integrable g volume) :
    Integrable (fun z ↦ g (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) volume := by
  let me := measurableEquiv_scatteredFlowEquiv hΦ ΔP ΔX T t ij
  have hcoe : (me : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ))) =
      scatteredFlowEquiv Φ ΔP ΔX T t ij := rfl
  have hemb : MeasurableEmbedding (scatteredFlowEquiv Φ ΔP ΔX T t ij) :=
    hcoe ▸ me.measurableEmbedding
  exact ((measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).integrable_comp_emb hemb).mpr hg

end ContinuityAndSimplexHelpers

/-! ### Backward observable series and Fubini reduction (Section 2.3.3) -/

section BackwardObservableSeries

variable {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- `bwWignerResolventTimeIntegrand` equals the sum of `bwWignerResolventPathTerm` over all
`n`-tuples of stencil index pairs. -/
theorem bwWignerResolventTimeIntegrand_eq_sum_pathTerm (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) (τ : Fin n → ℝ) :
    bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n z t τ =
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        bwWignerResolventPathTerm Φ ΔP ΔX γ fw₀ n z t τ ij := by
  rw [bwWignerResolventTimeIntegrand_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [bwWignerResolventPathTerm_def]; ring

/-- Single-path backward observable integrand of `\label{An}` (Section 2.3.3, lines 524–525). -/
noncomputable def bwObservablePathIntegrand (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  γ ^ n * Real.exp (-T * γ) * A z T *
    (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
    fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0)

/-- Unfolding equation for `bwObservablePathIntegrand`. -/
theorem bwObservablePathIntegrand_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwObservablePathIntegrand Φ ΔP ΔX γ T A fw₀ n z t ij =
      γ ^ n * Real.exp (-T * γ) * A z T *
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0) := by rfl

/-- Stencil-summed backward observable integrand at `(z, t)` in `\label{An}`. -/
noncomputable def bwObservableStencilSum (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ) : ℝ :=
  γ ^ n * Real.exp (-T * γ) * A z T *
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0)

/-- Unfolding equation for `bwObservableStencilSum`. -/
theorem bwObservableStencilSum_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ) :
    bwObservableStencilSum Φ ΔP ΔX γ T A fw₀ n z t =
      γ ^ n * Real.exp (-T * γ) * A z T *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0) := by rfl

/-- `bwObservableStencilSum` is the sum of `bwObservablePathIntegrand` over stencil tuples. -/
theorem bwObservableStencilSum_eq_sum_pathIntegrand (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ) :
    bwObservableStencilSum Φ ΔP ΔX γ T A fw₀ n z t =
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        bwObservablePathIntegrand Φ ΔP ΔX γ T A fw₀ n z t ij := by
  rw [bwObservableStencilSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [bwObservablePathIntegrand_def]; ring

/-- Inserting `f_n` into the observable expectation series produces `bwObservableStencilSum`. -/
theorem bwObservableStencilSum_eq_bwWignerResolventTimeIntegrand_mul
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ) :
    bwObservableStencilSum Φ ΔP ΔX γ T A fw₀ n z t =
      bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n z T t * A z T := by
  rw [bwObservableStencilSum_def, bwWignerResolventTimeIntegrand_def]
  have hexp : -T * γ = -γ * T := by ring
  rw [hexp]; ring

/-- Backward observable phase-space sum-integral for a fixed `n`-step time tuple `t`. -/
noncomputable def bwObservablePhaseSpaceIntegral (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) (t : Fin n → ℝ) : ℝ :=
  γ ^ n * Real.exp (-T * γ) *
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        ∫ z, A z T * fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0)

/-- Unfolding equation for `bwObservablePhaseSpaceIntegral`. -/
theorem bwObservablePhaseSpaceIntegral_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) (t : Fin n → ℝ) :
    bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n t =
      γ ^ n * Real.exp (-T * γ) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            ∫ z, A z T * fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0) := by rfl

/-- When each path integrand is integrable on phase space, the phase-space integral of
`bwObservableStencilSum` equals `bwObservablePhaseSpaceIntegral`. -/
theorem integral_bwObservableStencilSum_eq (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) (t : Fin n → ℝ)
    (hint : ∀ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      Integrable (fun z ↦ A z T * fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0)) volume) :
    (∫ z, bwObservableStencilSum Φ ΔP ΔX γ T A fw₀ n z t) =
      bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n t := by
  simp only [bwObservableStencilSum_def, bwObservablePhaseSpaceIntegral_def]
  have hpoint :
      (fun z ↦ γ ^ n * Real.exp (-T * γ) * A z T *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0)) =
        fun z ↦ γ ^ n * Real.exp (-T * γ) *
          ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
              (A z T * fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0)) := by
    ext z; rw [mul_assoc (γ ^ n * Real.exp (-T * γ)), Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  rw [hpoint, integral_const_mul, integral_finsetSum]
  · congr 1; exact Finset.sum_congr rfl fun ij _ ↦ integral_const_mul _ _
  · exact fun ij hij ↦ (hint ij hij).const_mul _

/-- Full simplex-integrated `n`-th backward observable resolvent contribution `⟨A⟩_n(T)`
(`\label{An}`, Section 2.3.3, lines 523–526). -/
noncomputable def bwObservableResolventTerm (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) : ℝ :=
  iteratedBwTimeIntegral n T (bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n)

/-- Unfolding equation for `bwObservableResolventTerm`. -/
theorem bwObservableResolventTerm_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) :
    bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n =
      iteratedBwTimeIntegral n T (bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n) := by rfl

private lemma continuous_bwWignerIntegrand_surrogate {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ T : ℝ) {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (n : ℕ) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      γ ^ n * Real.exp (-γ * T) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            fw₀ (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1)) := by
  refine continuous_const.mul (continuous_finsetSum _ fun ij _ ↦ ?_)
  exact continuous_const.mul (hfw₀.comp (continuous_scatteredFlowEquiv_z_t hflow ΔP ΔX T n ij))

private lemma integrable_scattered_mul {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C)
    (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      A q.1 T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1))
      (volume.prod (volume.restrict (bwSimplex n 0 T))) := by
  have hcont : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      A q.1 T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1)) :=
    (hA_cont.comp continuous_fst).mul
      (hfw₀_cont.comp (continuous_scatteredFlowEquiv_z_t hflow ΔP ΔX T n ij))
  have hint_slice : ∀ t : Fin n → ℝ,
      Integrable (fun z ↦ A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) volume := by
    intro t
    have hcomp : Integrable (fun z ↦ fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) volume :=
      integrable_comp_scatteredFlowEquiv hΦ ΔP ΔX T t ij hfw₀_int
    refine hcomp.norm.const_mul (max C 0) |>.mono'
      ((hA_cont.mul (hfw₀_cont.comp
        ((continuous_scatteredFlowEquiv_z_t hflow ΔP ΔX T n ij).comp
          (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hA_bd z).trans (le_max_left C 0)) le_rfl (abs_nonneg _) (le_max_right C 0)
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hint_slice, ?_⟩
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have : Fact (volume (bwSimplex n 0 T) < ⊤) := ⟨volume_bwSimplex_lt_top n 0 T⟩
  have hbound : ∀ t : Fin n → ℝ,
      ‖∫ z, ‖A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖‖ ≤
        max C 0 * ∫ z₀, ‖fw₀ z₀‖ := fun t ↦ by
    have heq_norm : (∫ z, ‖A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖) ≤
        ∫ z, max C 0 * ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖ := by
      refine integral_mono (hint_slice t).norm ?_ fun z ↦ ?_
      · exact (integrable_comp_scatteredFlowEquiv hΦ ΔP ΔX T t ij
          hfw₀_int).norm.const_mul (max C 0)
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hA_bd z).trans (le_max_left C 0)) le_rfl (abs_nonneg _) hC0
    have hinv : (∫ z, max C 0 * ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖) =
        max C 0 * ∫ z₀, ‖fw₀ z₀‖ := by
      rw [integral_const_mul,
        integral_comp_scatteredFlowEquiv hΦ ΔP ΔX T t ij (fun z₀ ↦ ‖fw₀ z₀‖)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact heq_norm.trans_eq hinv
  exact Integrable.of_mem_Icc (-(max C 0 * ∫ z₀, ‖fw₀ z₀‖)) (max C 0 * ∫ z₀, ‖fw₀ z₀‖)
    hcont.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable.aemeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      have h0 : 0 ≤ ∫ z, ‖A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have hb := hbound t
      rw [Real.norm_of_nonneg h0] at hb
      exact ⟨by linarith, hb⟩)

private lemma continuous_bwObsPhaseSpaceSurrogate {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX γ T : ℝ)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_int : Integrable fw₀ volume)
    {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    Continuous (fun t : Fin n → ℝ ↦
      γ ^ n * Real.exp (-T * γ) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            ∫ z, A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) := by
  refine continuous_const.mul (continuous_finsetSum _ fun ij _ ↦ continuous_const.mul ?_)
  have heq : (fun t : Fin n → ℝ ↦ ∫ z, A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) =
      fun t : Fin n → ℝ ↦ ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z₀) T := by
    ext t
    have hpt : (fun z ↦ A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) =
        fun z ↦ fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z) *
          A ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm
            (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) T := by
      ext z; rw [Equiv.symm_apply_apply, mul_comm]
    rw [hpt]
    exact integral_comp_scatteredFlowEquiv hΦ ΔP ΔX T t ij
      (fun z₀ ↦ fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z₀) T)
  rw [heq]
  refine continuous_of_dominated (bound := fun z₀ ↦ max C 0 * ‖fw₀ z₀‖)
    (fun t ↦ ?_) (fun t ↦ Filter.Eventually.of_forall fun z₀ ↦ ?_)
    (hfw₀_int.norm.const_mul (max C 0)) (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  · exact (hfw₀_int.aestronglyMeasurable.mul
      (hA_cont.comp ((continuous_scatteredFlowEquiv_symm_z_t hflow ΔP ΔX T n ij).comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
    exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _) (le_max_right C 0)
  · exact continuous_const.mul (hA_cont.comp
      ((continuous_scatteredFlowEquiv_symm_z_t hflow ΔP ΔX T n ij).comp
        (continuous_const.prodMk continuous_id)))

/-- **Section 2.3.3 Derivation Theorem**: for `0 ≤ T`, jointly continuous volume-preserving `Φ`,
continuous `L¹` initial
Wigner function `fw₀`, and bounded continuous observable `A (·) T`, integrating
`bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z T * A z T` over phase space yields
`bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n`. -/
theorem wignerObservableTerm_bwWignerResolventTerm_eq {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    wignerObservableTerm (bwWignerResolventTerm Φ ΔP ΔX γ fw₀) A n T =
      bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
  let S_fw : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) → ℝ := fun z t ↦
    γ ^ n * Real.exp (-γ * T) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)
  let S_obs : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) → ℝ := fun q ↦
    γ ^ n * Real.exp (-T * γ) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          (A q.1 T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1))
  let S_phase : (Fin n → ℝ) → ℝ := fun t ↦
    γ ^ n * Real.exp (-T * γ) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          ∫ z, A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)
  have hbw_eq : ∀ z, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z T =
      ∫ t in bwSimplex n 0 T, S_fw z t := fun z ↦ by
    have hcont : Continuous (fun t ↦ S_fw z t) :=
      (continuous_bwWignerIntegrand_surrogate hflow ΔP ΔX γ T hfw₀_cont n).comp
        (continuous_const.prodMk continuous_id)
    rw [bwWignerResolventTerm_def, iteratedBwTimeIntegral_def]
    have hsur : iteratedBwTimeIntegralFrom n 0 T
          (fun τ ↦ bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n z T τ) =
        iteratedBwTimeIntegralFrom n 0 T (S_fw z) :=
      iteratedBwTimeIntegralFrom_eq_of_mem_bwSimplex n hT fun t ht ↦ by
        rw [bwWignerResolventTimeIntegrand_def]
        dsimp only [S_fw]
        congr 1
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        have hmem := mem_bwSimplex_iff.mp ht
        rw [bwScatteredTrajectory_zero_eq_scatteredFlowEquiv Φ ΔP ΔX T z hmem.2
          (fun k ↦ (hmem.1 k).1.le) ij]
    rw [hsur, ← setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom n hT _ hcont]
  have hS_obs_eq : ∀ z t, S_fw z t * A z T = S_obs (z, t) := fun z t ↦ by
    dsimp only [S_fw, S_obs]
    rw [show -γ * T = -T * γ by ring, mul_assoc (γ ^ n * Real.exp (-T * γ)), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ by ring
  have hS_obs_int : Integrable S_obs (volume.prod (volume.restrict (bwSimplex n 0 T))) := by
    have hsum : Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            (A q.1 T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1)))
        (volume.prod (volume.restrict (bwSimplex n 0 T))) := by
      refine integrable_finsetSum _ fun ij _ ↦ ?_
      exact (integrable_scattered_mul hflow hΦ ΔP ΔX T hA_cont hfw₀_cont hfw₀_int
        hA_bd n ij).const_mul _
    exact hsum.const_mul _
  have hphase_eq : ∀ t, (∫ z, S_obs (z, t)) = S_phase t := fun t ↦ by
    dsimp only [S_obs, S_phase]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun ij _ ↦ integral_const_mul _ _
    · intro ij _
      have hint_slice : Integrable
          (fun z ↦ A z T * fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) volume := by
        have hcomp : Integrable (fun z ↦ fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) volume :=
          integrable_comp_scatteredFlowEquiv hΦ ΔP ΔX T t ij hfw₀_int
        refine hcomp.norm.const_mul (max C 0) |>.mono'
          ((hA_cont.mul (hfw₀_cont.comp
            ((continuous_scatteredFlowEquiv_z_t hflow ΔP ΔX T n ij).comp
              (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hA_bd z).trans (le_max_left C 0)) le_rfl (abs_nonneg _)
          (le_max_right C 0)
      exact hint_slice.const_mul _
  have hbw_phase_eq : ∀ t ∈ bwSimplex n 0 T,
      S_phase t = bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n t := fun t ht ↦ by
    dsimp only [S_phase]
    rw [bwObservablePhaseSpaceIntegral_def]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hmem := mem_bwSimplex_iff.mp ht
    rw [bwScatteredTrajectory_zero_eq_scatteredFlowEquiv Φ ΔP ΔX T z hmem.2
      (fun k ↦ (hmem.1 k).1.le) ij]
  have hS_phase_cont : Continuous S_phase :=
    continuous_bwObsPhaseSpaceSurrogate hflow hΦ ΔP ΔX γ T hA_cont hfw₀_int hA_bd n
  calc
    wignerObservableTerm (bwWignerResolventTerm Φ ΔP ΔX γ fw₀) A n T
      = ∫ z, (∫ t in bwSimplex n 0 T, S_fw z t) * A z T := by
          simp only [wignerObservableTerm_eq_wignerObservableExpectation,
            wignerObservableExpectation_def, hbw_eq]
    _ = ∫ z, ∫ t in bwSimplex n 0 T, S_obs (z, t) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [← integral_mul_const]
          exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ hS_obs_eq z t)
    _ = ∫ t in bwSimplex n 0 T, ∫ z, S_obs (z, t) := integral_integral_swap hS_obs_int
    _ = ∫ t in bwSimplex n 0 T, S_phase t := by
          refine integral_congr_ae (Filter.Eventually.of_forall hphase_eq)
    _ = iteratedBwTimeIntegralFrom n 0 T S_phase :=
          setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom n hT S_phase hS_phase_cont
    _ = bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
          rw [bwObservableResolventTerm_def, iteratedBwTimeIntegral_def]
          exact iteratedBwTimeIntegralFrom_eq_of_mem_bwSimplex n hT hbw_phase_eq

end BackwardObservableSeries

/-! ### Adjoint weak formulation and kernel duality (Section 2.4.1) -/

section AdjointWeakFormulation

variable {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- Free (initial) term `f_i(p, x, t) = e^{-t γ} f_{w_0}(p(0), x(0))` of `\label{eq:fh1}`. -/
noncomputable def wignerInitialTerm (Φ : NewtonianPhaseFlow m F) (γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  Real.exp (-t * γ) * fw₀ (bwFlow Φ 0 z.1 z.2 t)

/-- Unfolding equation for `wignerInitialTerm`. -/
theorem wignerInitialTerm_def (Φ : NewtonianPhaseFlow m F) (γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) :
    wignerInitialTerm Φ γ fw₀ z t =
      Real.exp (-t * γ) * fw₀ (bwFlow Φ 0 z.1 z.2 t) := by rfl

/-- Liouville phase-space transformation in the adjoint weak formulation (Section 2.4.1, lines
551–552): for any volume-preserving Newtonian phase flow `Φ`,
`∫ dp ∫ dx e^{-t γ} f_{w_0}(p(0), x(0)) g(p, x)` equals
`∫ dp ∫ dx e^{-t γ} f_{w_0}(p, x) g(p'(t), x'(t))`. -/
theorem integral_exp_mul_fw0_bwFlow_mul_eq {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (γ t : ℝ)
    (fw₀ g : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) :
    (∫ z, (Real.exp (-t * γ) * fw₀ (bwFlow Φ 0 z.1 z.2 t)) * g z) =
      ∫ z, Real.exp (-t * γ) * fw₀ z * g (fwFlow Φ t z.1 z.2 0) := by
  let t0 : Fin 0 → ℝ := Fin.elim0
  let ij0 : Fin 0 → (Fin 2 → ℤ) × (Fin 2 → ℤ) := Fin.elim0
  have hpoint :
      (fun z ↦ (Real.exp (-t * γ) * fw₀ (bwFlow Φ 0 z.1 z.2 t)) * g z) =
        fun z ↦ Real.exp (-t * γ) * fw₀ (scatteredFlowEquiv Φ 0 0 t t0 ij0 z) *
          g ((scatteredFlowEquiv Φ 0 0 t t0 ij0).symm
            (scatteredFlowEquiv Φ 0 0 t t0 ij0 z)) := by
    ext z; rw [Equiv.symm_apply_apply]; simp [scatteredFlowEquiv_zero, bwFlow_def]
  rw [hpoint, integral_comp_scatteredFlowEquiv hΦ 0 0 t t0 ij0
    (fun z₀ ↦ Real.exp (-t * γ) * fw₀ z₀ *
      g ((scatteredFlowEquiv Φ 0 0 t t0 ij0).symm z₀))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  simp [scatteredFlowEquiv_zero, fwFlow_def]

/-- Single-step shifted-flow kernel duality (`\label{eq:fh4}`, Section 2.4.1, lines 562–586):
integrating against a backward shifted state `(bwFlow Φ t' z t) + (i ΔP, j ΔX)` equals
integrating against the forward flow from the inversely shifted state `(z' - (i ΔP, j ΔX))` by
Liouville volume preservation. -/
theorem integral_phaseShift_bwFlow_mul_eq {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX t' t : ℝ) (i j : Fin 2 → ℤ)
    (f g : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) :
    (∫ z, f (phaseShift1D ΔP (bwFlow Φ t' z.1 z.2 t).1 i,
        phaseShift1D ΔX (bwFlow Φ t' z.1 z.2 t).2 j) * g z) =
      ∫ z', f z' * g (fwFlow Φ t (phaseShift1D (-ΔP) z'.1 i) (phaseShift1D (-ΔX) z'.2 j) t') := by
  let e : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    (Φ.flowEquiv t' t).trans (phaseShiftEquiv ΔP ΔX i j)
  have he_flow : MeasurePreserving (Φ.flowEquiv t' t) volume volume := by
    have hc : (Φ.flowEquiv t' t : _ → _) = Φ.flow t' t :=
      funext fun z ↦ Φ.flowEquiv_apply t' t z
    rw [hc]; exact isVolumePreservingFlow_iff.mp hΦ t' t
  have he_flow_symm : MeasurePreserving (Φ.flowEquiv t' t).symm volume volume := by
    have hc : ((Φ.flowEquiv t' t).symm : _ → _) = Φ.flow t t' :=
      funext fun z ↦ Φ.flowEquiv_symm_apply t' t z
    rw [hc]; exact isVolumePreservingFlow_iff.mp hΦ t t'
  have he_mp : MeasurePreserving e volume volume :=
    (measurePreserving_phaseShiftEquiv ΔP ΔX i j).comp he_flow
  have he_symm_mp : MeasurePreserving e.symm volume volume :=
    he_flow_symm.comp (measurePreserving_phaseShiftEquiv_symm ΔP ΔX i j)
  let me : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    { toEquiv := e
      measurable_toFun := he_mp.measurable
      measurable_invFun := he_symm_mp.measurable }
  have hcoe : (me : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ))) = e := rfl
  have hemb : MeasurableEmbedding e := hcoe ▸ me.measurableEmbedding
  have hpoint :
      (fun z ↦ f (phaseShift1D ΔP (bwFlow Φ t' z.1 z.2 t).1 i,
          phaseShift1D ΔX (bwFlow Φ t' z.1 z.2 t).2 j) * g z) =
        fun z ↦ f (e z) * g (e.symm (e z)) := by
    ext z
    rw [Equiv.symm_apply_apply]
    simp [e, bwFlow_def, Φ.flowEquiv_apply, phaseShiftEquiv_apply]
  rw [hpoint, he_mp.integral_comp hemb (fun z' ↦ f z' * g (e.symm z'))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)
  simp [e, fwFlow_def, phaseShiftEquiv_symm_apply, Φ.flowEquiv_symm_apply]

/-- `n`-th series contribution `⟨A⟩_n(T)` in the adjoint weak formulation (`\label{eq:ATfw}`,
Section 2.4.1, line 557): for `n = 0`, the `δ(T - t)` factor in `g_0 = A_T` collapses the time
integral to `t = T`; for `n = k + 1`, the regular adjoint resolvent term `g_{k+1}` is integrated
over `t ∈ [0, T]`. -/
noncomputable def adjointObservableTerm (Φ : NewtonianPhaseFlow m F) (γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (gn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, T =>
    ∫ z : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      Real.exp (-T * γ) * fw₀ z * gn 0 (fwFlow Φ T z.1 z.2 0) T
  | k + 1, T =>
    ∫ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), ∫ t in (0 : ℝ)..T,
      Real.exp (-t * γ) * fw₀ z * gn (k + 1) (fwFlow Φ t z.1 z.2 0) t

/-- Unfolding equation for `adjointObservableTerm` at `n = 0`. -/
@[simp, grind =]
theorem adjointObservableTerm_zero (Φ : NewtonianPhaseFlow m F) (γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (gn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (T : ℝ) :
    adjointObservableTerm Φ γ fw₀ gn 0 T =
      ∫ z : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        Real.exp (-T * γ) * fw₀ z * gn 0 (fwFlow Φ T z.1 z.2 0) T := by rfl

/-- Unfolding equation for `adjointObservableTerm` at `n = k + 1`. -/
theorem adjointObservableTerm_succ (Φ : NewtonianPhaseFlow m F) (γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (gn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (k : ℕ) (T : ℝ) :
    adjointObservableTerm Φ γ fw₀ gn (k + 1) T =
      ∫ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), ∫ t in (0 : ℝ)..T,
        Real.exp (-t * γ) * fw₀ z * gn (k + 1) (fwFlow Φ t z.1 z.2 0) t := by rfl

/-- By Liouville volume preservation, the inner product of `wignerInitialTerm` with `gn 0` at time
`T` equals `adjointObservableTerm Φ γ fw₀ gn 0 T`. -/
theorem integral_wignerInitialTerm_mul_eq_adjointObservableTerm_zero {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (gn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (T : ℝ) :
    (∫ z, wignerInitialTerm Φ γ fw₀ z T * gn 0 z T) =
      adjointObservableTerm Φ γ fw₀ gn 0 T :=
  integral_exp_mul_fw0_bwFlow_mul_eq hΦ γ T fw₀ (fun z ↦ gn 0 z T)

/-- By Liouville volume preservation and Fubini's theorem, the spacetime inner product of
`wignerInitialTerm` with `gn (k + 1)` over `z ∈ ℝ² × ℝ²` and `t ∈ [0, T]` equals
`adjointObservableTerm Φ γ fw₀ gn (k + 1) T` (Section 2.4.1, lines 551–557). -/
theorem integral_wignerInitialTerm_mul_eq_adjointObservableTerm_succ {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (gn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (k : ℕ)
    (hint : Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        Real.exp (-q.2 * γ) * fw₀ q.1 * gn (k + 1) (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T)))) :
    (∫ t in (0 : ℝ)..T, ∫ z, wignerInitialTerm Φ γ fw₀ z t * gn (k + 1) z t) =
      adjointObservableTerm Φ γ fw₀ gn (k + 1) T := by
  have hslice : ∀ t : ℝ,
      (∫ z, wignerInitialTerm Φ γ fw₀ z t * gn (k + 1) z t) =
        ∫ z, Real.exp (-t * γ) * fw₀ z * gn (k + 1) (fwFlow Φ t z.1 z.2 0) t := fun t ↦
    integral_exp_mul_fw0_bwFlow_mul_eq hΦ γ t fw₀ (fun z ↦ gn (k + 1) z t)
  simp_rw [hslice, adjointObservableTerm_succ, intervalIntegral.integral_of_le hT]
  exact (integral_integral_swap hint).symm

/-- Adjoint Liouville–Neumann series expansion of the expectation value (`\label{eq:ATfw}`, Section
2.4.1, line 557): combining the `t = T` singular `g_0` term with the time-integrated regular
adjoint series `g_reg(z, t) = ∑' k, gn (k + 1) z t` over `t ∈ [0, T]` yields
`∑' n, adjointObservableTerm Φ γ fw₀ gn n T`. -/
theorem adjointObservableExpectation_eq_tsum (Φ : NewtonianPhaseFlow m F) (γ : ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    {g_reg : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {gn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    (hg : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) T, g_reg z t = ∑' k : ℕ, gn (k + 1) z t)
    (hint : ∀ k : ℕ,
      Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        Real.exp (-q.2 * γ) * fw₀ q.1 * gn (k + 1) (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2)
        (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))))
    (hnorm : Summable (fun k : ℕ ↦
      ∫ q, ‖Real.exp (-q.2 * γ) * fw₀ q.1 * gn (k + 1) (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2‖
        ∂(volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))))) :
    (∫ z, Real.exp (-T * γ) * fw₀ z * gn 0 (fwFlow Φ T z.1 z.2 0) T) +
      (∫ z, ∫ t in (0 : ℝ)..T, Real.exp (-t * γ) * fw₀ z * g_reg (fwFlow Φ t z.1 z.2 0) t) =
      ∑' n : ℕ, adjointObservableTerm Φ γ fw₀ gn n T := by
  let μ : Measure (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) :=
    volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))
  let F : ℕ → (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) → ℝ := fun k q ↦
    Real.exp (-q.2 * γ) * fw₀ q.1 * gn (k + 1) (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2
  have hterm_eq : ∀ k : ℕ, (∫ q, F k q ∂μ) = adjointObservableTerm Φ γ fw₀ gn (k + 1) T :=
    fun k ↦ by
      rw [integral_prod (F k) (hint k)]
      simp_rw [adjointObservableTerm_succ, intervalIntegral.integral_of_le hT]
      rfl
  have hsum_succ : Summable (fun k : ℕ ↦ adjointObservableTerm Φ γ fw₀ gn (k + 1) T) := by
    refine Summable.of_norm_bounded hnorm fun k ↦ ?_
    rw [← hterm_eq k]
    exact norm_integral_le_integral_norm (F k)
  have hsum_all : Summable (fun n : ℕ ↦ adjointObservableTerm Φ γ fw₀ gn n T) :=
    (summable_nat_add_iff 1).mp hsum_succ
  have hF_enorm_lt : (∑' k : ℕ, ∫⁻ q, ‖F k q‖ₑ ∂μ) < ⊤ := by
    have hcongr : ∀ k : ℕ, (∫⁻ q, ‖F k q‖ₑ ∂μ) = ENNReal.ofReal (∫ q, ‖F k q‖ ∂μ) :=
      fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hint k)).symm
    simp_rw [hcongr]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm]
    exact ENNReal.ofReal_lt_top
  have hF_tsum_int : Integrable (fun q ↦ ∑' k : ℕ, F k q) μ := by
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦ (hint k).aestronglyMeasurable
    refine ⟨by fun_prop, ?_⟩
    refine lt_of_le_of_lt ?_ hF_enorm_lt
    rw [← lintegral_tsum (fun k ↦ (hmeas k).eNorm)]
    exact lintegral_mono fun q ↦ eNorm_tsum_le_tsum_eNorm
  have hreg_eq :
      (∫ z, ∫ t in (0 : ℝ)..T, Real.exp (-t * γ) * fw₀ z * g_reg (fwFlow Φ t z.1 z.2 0) t) =
        ∑' k : ℕ, adjointObservableTerm Φ γ fw₀ gn (k + 1) T := by
    calc
      (∫ z, ∫ t in (0 : ℝ)..T, Real.exp (-t * γ) * fw₀ z * g_reg (fwFlow Φ t z.1 z.2 0) t)
        = ∫ z, ∫ t in Set.Ioc (0 : ℝ) T, ∑' k : ℕ, F k (z, t) := by
            simp_rw [intervalIntegral.integral_of_le hT]
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
            rw [hg _ t ⟨ht.1.le, ht.2⟩, tsum_mul_left]
      _ = ∫ q, (∑' k : ℕ, F k q) ∂μ := (integral_prod (fun q ↦ ∑' k : ℕ, F k q) hF_tsum_int).symm
      _ = ∑' k : ℕ, ∫ q, F k q ∂μ := (integral_tsum_of_summable_integral_norm hint hnorm).symm
      _ = ∑' k : ℕ, adjointObservableTerm Φ γ fw₀ gn (k + 1) T := by simp_rw [hterm_eq]
  rw [hsum_all.tsum_eq_zero_add, adjointObservableTerm_zero, hreg_eq]

end AdjointWeakFormulation

/-! ### Adjoint resolvent term `g_n` and one-step forward recursion -/

section AdjointResolventSeries

variable {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- Stencil-summed time integrand of the `n`-th adjoint resolvent term `g_n(p'(t_1), x'(t_1), t_1)`
in `\label{eq:gn}` (Section 2.4.3, lines 613–617). -/
noncomputable def adjointResolventTimeIntegrand (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (n : ℕ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t₁ : ℝ) (t : Fin n → ℝ) : ℝ :=
  γ ^ n * Real.exp (-(T - t₁) * γ) *
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T

/-- Unfolding equation for `adjointResolventTimeIntegrand`. -/
theorem adjointResolventTimeIntegrand_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (n : ℕ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t₁ : ℝ) (t : Fin n → ℝ) :
    adjointResolventTimeIntegrand Φ ΔP ΔX γ T A n z₀ t₁ t =
      γ ^ n * Real.exp (-(T - t₁) * γ) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T := by rfl

/-- For `n = 0` at `t_1 = T`, `adjointResolventTimeIntegrand` reduces to
`A(p_0'(T), x_0'(T), T)` (line 619). -/
@[simp, grind =]
theorem adjointResolventTimeIntegrand_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 0 → ℝ) :
    adjointResolventTimeIntegrand Φ ΔP ΔX γ T A 0 z₀ T t =
      A (fwFlow Φ T z₀.1 z₀.2 0) T := by
  simp [adjointResolventTimeIntegrand_def]

/-- Full simplex-integrated `n`-th adjoint resolvent term `g_n(p'(t_1), x'(t_1), t_1)`
(`\label{eq:gn}`, lines 613–619): for `n = 0`, evaluates `A z t`; for `n = k + 1`, integrates over
the remaining forward simplex `t₁ < t₂ < … < t_{k+1} < T`. -/
noncomputable def adjointResolventTermFn (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) :
    ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ
  | 0, z, t => A z t
  | k + 1, z₁, t₁ =>
    γ ^ (k + 1) * Real.exp (-(T - t₁) * γ) *
      iteratedFwTimeIntegralFrom k t₁ T (fun σ ↦
        ∑ ij₁ ∈ stencilPairs,
          ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
            wignerStencilAlpha ij₁.1 ij₁.2 *
              (∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2) *
              A (fwScatteredTrajectoryFrom Φ ΔP ΔX t₁
                (phaseShift1D (-ΔP) z₁.1 ij₁.1, phaseShift1D (-ΔX) z₁.2 ij₁.2)
                σ ij' T) T)

@[simp, grind =]
theorem adjointResolventTermFn_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) :
    adjointResolventTermFn Φ ΔP ΔX γ T A 0 z t = A z t := by rfl

/-- Unfolding equation for `adjointResolventTermFn` at `k + 1`. -/
theorem adjointResolventTermFn_succ (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (k : ℕ)
    (z₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t₁ : ℝ) :
    adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) z₁ t₁ =
      γ ^ (k + 1) * Real.exp (-(T - t₁) * γ) *
        iteratedFwTimeIntegralFrom k t₁ T (fun σ ↦
          ∑ ij₁ ∈ stencilPairs,
            ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
              wignerStencilAlpha ij₁.1 ij₁.2 *
                (∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2) *
                A (fwScatteredTrajectoryFrom Φ ΔP ΔX t₁
                  (phaseShift1D (-ΔP) z₁.1 ij₁.1, phaseShift1D (-ΔX) z₁.2 ij₁.2)
                  σ ij' T) T) := by rfl

/-- Explicit `n = 1` formula for `adjointResolventTermFn`:
`g_1(z_1, t_1) = γ e^{-(T - t_1) γ} ∑ α_{i_1, j_1} A(fwFlow Φ T (z_1 - (i_1 ΔP, j_1 ΔX)) t_1, T)`.
-/
theorem adjointResolventTermFn_one (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (z₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t₁ : ℝ) :
    adjointResolventTermFn Φ ΔP ΔX γ T A 1 z₁ t₁ =
      γ * Real.exp (-(T - t₁) * γ) *
        ∑ ij₁ ∈ stencilPairs,
          wignerStencilAlpha ij₁.1 ij₁.2 *
            A (fwFlow Φ T (phaseShift1D (-ΔP) z₁.1 ij₁.1)
              (phaseShift1D (-ΔX) z₁.2 ij₁.2) t₁) T := by
  simp [adjointResolventTermFn, fwScatteredTrajectoryFrom_zero]

private noncomputable def fwScatteredFromSurrogate (Φ : NewtonianPhaseFlow m F)
    (ΔP ΔX t₀ : ℝ) (z' : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {k : ℕ}
    (σ : Fin k → ℝ) (ij' : Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (t' : ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  Φ.flow t' 0 (fwChainLocal Φ ΔP ΔX σ ij' (Φ.flow 0 t₀ z'))

private lemma fwScatteredTrajectoryFrom_eq_surrogate {k : ℕ} (Φ : NewtonianPhaseFlow m F)
    (ΔP ΔX t₀ : ℝ) (z' : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {σ : Fin k → ℝ} (hσ : StrictMono σ)
    (ij' : Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ)) {t' : ℝ} (ht' : ∀ l : Fin k, σ l < t') :
    fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z' σ ij' t' =
      fwScatteredFromSurrogate Φ ΔP ΔX t₀ z' σ ij' t' := by
  induction k generalizing t' with
  | zero =>
    simp [fwScatteredTrajectoryFrom_zero, fwScatteredFromSurrogate, fwFlow_def, fwChainLocal,
      Φ.flow_trans]
  | succ p ih =>
    rw [fwScatteredTrajectoryFrom_succ_of_gt Φ ΔP ΔX t₀ z' σ ij' (ht' (Fin.last p))]
    have hσ_prev : StrictMono (fun l : Fin p ↦ σ (Fin.castSucc l)) :=
      fun _ _ h ↦ hσ (Fin.castSucc_lt_castSucc_iff.mpr h)
    have hprev_lt : ∀ l : Fin p, σ (Fin.castSucc l) < σ (Fin.last p) :=
      fun l ↦ hσ (Fin.castSucc_lt_last l)
    rw [ih hσ_prev (fun l ↦ ij' (Fin.castSucc l)) hprev_lt]
    simp only [fwScatteredFromSurrogate, fwFlow_def, fwChainLocal, Equiv.trans_apply,
      singleScatterEquiv_symm_apply, phaseShiftEquiv_symm_apply, Φ.flow_trans]

private lemma continuous_fwScatteredFromSurrogate {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (k : ℕ) (ij' : Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : (ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) × (Fin k → ℝ) ↦
      fwScatteredFromSurrogate Φ ΔP ΔX q.1.1 q.1.2 q.2 ij' T) := by
  have hinit : Continuous (fun q : (ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) × (Fin k → ℝ) ↦
      Φ.flow 0 q.1.1 q.1.2) :=
    hflow.comp (continuous_const.prodMk
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)))
  have hchain :=
    (continuous_fwChainLocal hflow ΔP ΔX k ij').comp (hinit.prodMk continuous_snd)
  exact hflow.comp (continuous_const.prodMk (continuous_const.prodMk hchain))

/-- One-step forward Fredholm integral recursion for `adjointResolventTermFn`:
for `t₁ ≤ T`, jointly continuous `Φ.flow`, and continuous observable `A (·) T`,
`g_{k+2}(z_1, t_1) = ∫ t_2 in t_1..T, γ e^{-γ (t_2 - t_1)} ∑ α_{i_1, j_1}
g_{k+1}(fwFlow Φ t_2 (z_1 - (i_1 ΔP, j_1 ΔX)) t_1, t_2)`. -/
theorem adjointResolventTermFn_succ_eq_integral (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ T : ℝ) {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (k : ℕ)
    (z₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t₁ : ℝ} (ht₁ : t₁ ≤ T) :
    adjointResolventTermFn Φ ΔP ΔX γ T A (k + 2) z₁ t₁ =
      ∫ t₂ in t₁..T,
        γ * Real.exp (-γ * (t₂ - t₁)) *
          ∑ ij₁ ∈ stencilPairs,
            wignerStencilAlpha ij₁.1 ij₁.2 *
              adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1)
                (fwFlow Φ t₂ (phaseShift1D (-ΔP) z₁.1 ij₁.1)
                  (phaseShift1D (-ΔX) z₁.2 ij₁.2) t₁) t₂ := by
  let z_shift : (Fin 2 → ℤ) × (Fin 2 → ℤ) → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun ij₁ ↦
    (phaseShift1D (-ΔP) z₁.1 ij₁.1, phaseShift1D (-ΔX) z₁.2 ij₁.2)
  conv_lhs => dsimp only [adjointResolventTermFn]
  rw [iteratedFwTimeIntegralFrom_succ, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le ht₁, intervalIntegral.integral_of_le ht₁,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t₂ ht₂ ↦ ?_
  let z₂ : (Fin 2 → ℤ) × (Fin 2 → ℤ) → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun ij₁ ↦
    fwFlow Φ t₂ (z_shift ij₁).1 (z_shift ij₁).2 t₁
  let inner_sur : (Fin 2 → ℤ) × (Fin 2 → ℤ) → (Fin k → ℝ) → ℝ := fun ij₁ τ ↦
    ∑ ij₂ ∈ stencilPairs, ∑ ij'' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
      wignerStencilAlpha ij₂.1 ij₂.2 *
        (∏ l : Fin k, wignerStencilAlpha (ij'' l).1 (ij'' l).2) *
        A (fwScatteredFromSurrogate Φ ΔP ΔX t₂
          (phaseShift1D (-ΔP) (z₂ ij₁).1 ij₂.1, phaseShift1D (-ΔX) (z₂ ij₁).2 ij₂.2)
          τ ij'' T) T
  have hcont_sur : ∀ ij₁ ∈ stencilPairs,
      Continuous (fun τ : Fin k → ℝ ↦ wignerStencilAlpha ij₁.1 ij₁.2 * inner_sur ij₁ τ) := by
    intro ij₁ _
    refine continuous_const.mul (continuous_finsetSum _ fun ij₂ _ ↦
      continuous_finsetSum _ fun ij'' _ ↦ continuous_const.mul (hA_cont.comp ?_))
    let y₀ : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      (t₂, (phaseShift1D (-ΔP) (z₂ ij₁).1 ij₂.1, phaseShift1D (-ΔX) (z₂ ij₁).2 ij₂.2))
    exact (continuous_fwScatteredFromSurrogate hflow ΔP ΔX T k ij'').comp
      ((continuous_const (y := y₀)).prodMk continuous_id)
  have hfac : γ ^ (k + 2) * Real.exp (-(T - t₁) * γ) =
      γ * Real.exp (-γ * (t₂ - t₁)) * (γ ^ (k + 1) * Real.exp (-(T - t₂) * γ)) := by
    rw [pow_succ', show -(T - t₁) * γ = -γ * (t₂ - t₁) + -(T - t₂) * γ by ring, Real.exp_add]
    ring
  have hpeel : iteratedFwTimeIntegralFrom k t₂ T (fun τ ↦
        ∑ ij₁ ∈ stencilPairs,
          ∑ ij' ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ stencilPairs),
            wignerStencilAlpha ij₁.1 ij₁.2 *
              (∏ l : Fin (k + 1), wignerStencilAlpha (ij' l).1 (ij' l).2) *
              A (fwScatteredTrajectoryFrom Φ ΔP ΔX t₁ (z_shift ij₁)
                (Fin.cons t₂ τ) ij' T) T) =
      iteratedFwTimeIntegralFrom k t₂ T
        (fun τ ↦ ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 * inner_sur ij₁ τ) := by
    refine iteratedFwTimeIntegralFrom_eq_of_mem_fwSimplex k ht₂.2.le fun τ hτ ↦ ?_
    have hmem := mem_fwSimplex_iff.mp hτ
    refine Finset.sum_congr rfl fun ij₁ _ ↦ ?_
    rw [finCons_stencil_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij'' _ ↦ ?_
    have hcons :
        fwScatteredTrajectoryFrom Φ ΔP ΔX t₁ (z_shift ij₁)
          (Fin.cons t₂ τ) (Fin.cons ij₂ ij'') T =
          fwScatteredFromSurrogate Φ ΔP ΔX t₂
            (phaseShift1D (-ΔP) (z₂ ij₁).1 ij₂.1,
             phaseShift1D (-ΔX) (z₂ ij₁).2 ij₂.2) τ ij'' T := by
      rw [fwScatteredTrajectoryFrom_cons_eq Φ ΔP ΔX t₁ (z_shift ij₁) t₂ τ ij₂ ij''
        ht₂.2 (fun l ↦ (hmem.1 l).1)]
      exact fwScatteredTrajectoryFrom_eq_surrogate Φ ΔP ΔX t₂ _ hmem.2 ij''
        (fun l ↦ (hmem.1 l).2)
    rw [hcons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hrhs : ∀ ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (z₂ ij₁) t₂ =
        γ ^ (k + 1) * Real.exp (-(T - t₂) * γ) *
          iteratedFwTimeIntegralFrom k t₂ T (inner_sur ij₁) := fun ij₁ ↦ by
    dsimp only [adjointResolventTermFn]
    congr 1
    refine iteratedFwTimeIntegralFrom_eq_of_mem_fwSimplex k ht₂.2.le fun τ hτ ↦ ?_
    have hmem := mem_fwSimplex_iff.mp hτ
    refine Finset.sum_congr rfl fun ij₂ _ ↦ Finset.sum_congr rfl fun ij'' _ ↦ ?_
    rw [fwScatteredTrajectoryFrom_eq_surrogate Φ ΔP ΔX t₂ _ hmem.2 ij'' (fun l ↦ (hmem.1 l).2)]
  rw [hpeel, iteratedFwTimeIntegralFrom_finset_sum k t₂ T stencilPairs _ hcont_sur, hfac, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij₁ _ ↦ ?_
  rw [iteratedFwTimeIntegralFrom_const_mul, hrhs ij₁]
  ring

end AdjointResolventSeries

end Papers.arxiv_2310_08376
