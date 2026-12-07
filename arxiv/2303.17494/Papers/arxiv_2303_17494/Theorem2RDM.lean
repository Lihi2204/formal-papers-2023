module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v2), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.ModeContraction

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Theorem 2: Determinant Formula for `ρ_S^{cumul}` (§4.3 & §4.4.1)

Formalizes Section 4.3 (Theorem 2, `Eq. 682`) and Section 4.4.1 (`L701`) of
Etienne Granet, *"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v2`, under standard
Lean axioms (counterexamples to the transposed argument order in `Eq. 633` and the unsigned
sorted-basis formula in `Eq. 587` are formalized in `Theorem2Errata.lean`).

## Main declarations

* `Papers.arxiv_2303_17494.cumulRDMKernelDet`, `Papers.arxiv_2303_17494.cumulRDMDetTerm`:
  `M × M` determinant summand `det_{i,j}[ψ_t(x_i, α_{q_i}) ψ_t(y_i, α_{q_j})^*]` (`Eq. 682`).
* `Papers.arxiv_2303_17494.cumulativeRDM_eq_det`,
  `Papers.arxiv_2303_17494.theorem2_evolvedCumulativeRDM`: **Theorem 2**
  for arbitrary single-particle unitaries `U` and `dressedPsiOp`, with singleton (`S = {b}`) and
  two-box (`S = {b₁, b₂}`, `L701`) corollaries.

## Source correspondence

In `main.tex` (`arXiv:2303.17494v2`):
* §4.3, Theorem 2 (`\label{theocumul}`, Eqs. 633, 643–682): `cumulativeRDM_eq_det`,
  `theorem2_evolvedCumulativeRDM`.
* §4.4.1 (`L701`): `evolvedCumulativeRDM_pair_eq_det`.

## Formalization Notes

* `main.tex` Eq. (633) swaps the arguments of `ψ_t` inside the determinant relative to the proof
  at Eq. (682); see `theorem2_transposed_arg_counterexample` in `Theorem2Errata.lean`.
* `main.tex` Eq. (587) uses unsigned sorted subsets `|sort(x ∪ R)⟩`, whereas Eq. (649) places `x, y`
  in the first `M` slots; see `cumulativeRDM_unsigned_sorted_counterexample` in
  `Theorem2Errata.lean`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2303_17494

/-! ### 1. Finite-Product Infinite Sums over `Fin K → ι` -/

private def finConsEquiv {ι : Type*} (K : ℕ) : (Fin (K + 1) → ι) ≃ ι × (Fin K → ι) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := rfl

private lemma summable_norm_prod_pi_fin {ι : Type*} :
    ∀ {K : ℕ} (f : Fin K → ι → ℂ), (∀ j, Summable fun w : ι ↦ ‖f j w‖) →
      Summable fun R : Fin K → ι ↦ ‖∏ j : Fin K, f j (R j)‖
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact Summable.of_finite
  | K + 1, f, hf => by
    have ih : Summable fun R' : Fin K → ι ↦ ‖∏ j : Fin K, f j.succ (R' j)‖ :=
      summable_norm_prod_pi_fin (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    let g : ι × (Fin K → ι) → ℝ := fun p ↦ ‖f 0 p.1‖ * ‖∏ j : Fin K, f j.succ (p.2 j)‖
    have hprod : Summable g := by
      refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)).mpr ?_
      refine ⟨fun w ↦ ih.mul_left (‖f 0 w‖), ?_⟩
      change Summable fun w : ι ↦ ∑' R' : Fin K → ι, ‖f 0 w‖ * ‖∏ j : Fin K, f j.succ (R' j)‖
      simp_rw [tsum_mul_left]
      exact (hf 0).mul_right (∑' R' : Fin K → ι, ‖∏ j : Fin K, f j.succ (R' j)‖)
    have hcomp : Summable (g ∘ finConsEquiv K) := (finConsEquiv K).summable_iff.mpr hprod
    exact hcomp.congr fun R ↦ by
      change ‖f 0 (R 0)‖ * ‖∏ j : Fin K, f j.succ (R j.succ)‖ = ‖∏ j : Fin (K + 1), f j (R j)‖
      rw [← norm_mul, Fin.prod_univ_succ]

private lemma summable_prod_pi_fin {ι : Type*} {K : ℕ} (f : Fin K → ι → ℂ)
    (hf : ∀ j, Summable fun w : ι ↦ ‖f j w‖) :
    Summable fun R : Fin K → ι ↦ ∏ j : Fin K, f j (R j) :=
  (summable_norm_prod_pi_fin f hf).of_norm

private lemma tsum_prod_pi_fin {ι : Type*} :
    ∀ {K : ℕ} (f : Fin K → ι → ℂ), (∀ j, Summable fun w : ι ↦ ‖f j w‖) →
      (∑' R : Fin K → ι, ∏ j : Fin K, f j (R j)) = ∏ j : Fin K, ∑' w : ι, f j w
  | 0, _, _ => by
    simp [Finset.univ_eq_empty]
  | K + 1, f, hf => by
    have ih_norm : Summable fun R' : Fin K → ι ↦ ‖∏ j : Fin K, f j.succ (R' j)‖ :=
      summable_norm_prod_pi_fin (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    have ih_tsum := tsum_prod_pi_fin (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    let g : ι × (Fin K → ι) → ℂ := fun p ↦ f 0 p.1 * ∏ j : Fin K, f j.succ (p.2 j)
    have hprod_norm : Summable fun p : ι × (Fin K → ι) ↦ ‖g p‖ := by
      refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ?_
      refine ⟨fun w ↦ ?_, ?_⟩
      · simp_rw [g, norm_mul]; exact ih_norm.mul_left (‖f 0 w‖)
      · simp_rw [g, norm_mul, tsum_mul_left]
        exact (hf 0).mul_right (∑' R' : Fin K → ι, ‖∏ j : Fin K, f j.succ (R' j)‖)
    have hprod : Summable g := hprod_norm.of_norm
    rw [← (finConsEquiv K).symm.tsum_eq]
    have hcongr : (∑' p : ι × (Fin K → ι), ∏ j : Fin (K + 1), f j ((finConsEquiv K).symm p j)) =
        ∑' p : ι × (Fin K → ι), g p :=
      tsum_congr fun p ↦ by dsimp [g]; rw [Fin.prod_univ_succ]; rfl
    rw [hcongr, hprod.tsum_prod]
    simp_rw [g, tsum_mul_left, tsum_mul_right, ih_tsum, Fin.prod_univ_succ]

/-! ### 2. Extending StrictMono Mode Sums to Unrestricted `Fin (N - M) → WaveletMode n` -/

private lemma tsum_strictMono_rdmTerm_eq_tsum_pi {n M N : ℕ} (Ψ : SlaterSector n N)
    (hLe : M ≤ N) (x y : Fin M → WaveletMode n) :
    (((N - M).factorial : ℂ) *
        ∑' R : {R : Fin (N - M) → WaveletMode n // StrictMono R}, rdmTerm Ψ hLe x y R.1) =
      ∑' R : Fin (N - M) → WaveletMode n, rdmTerm Ψ hLe x y R := by
  classical
  let K := N - M
  let P : (Fin K → WaveletMode n) → Prop := Function.Injective
  have hProd : Summable fun p : {R : Fin K → WaveletMode n // StrictMono R} × Equiv.Perm (Fin K) ↦
      rdmTerm Ψ hLe x y p.1.1 :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun _ ↦ Summable.of_finite, by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul]
        exact (summable_norm_rdmTerm Ψ hLe x y).mul_left _⟩
    |>.of_norm
  have happly (p : {R : Fin K → WaveletMode n // StrictMono R} × Equiv.Perm (Fin K)) :
      (Matrix.strictMonoProdPermEquivInjective K (WaveletMode n) p).1 = p.1.1 ∘ p.2 :=
    funext fun i ↦ Matrix.strictMonoProdPermEquivInjective_apply p i
  have hInj_sum : Summable fun R : {R : Fin K → WaveletMode n // P R} ↦ rdmTerm Ψ hLe x y R.1 :=
    ((Matrix.strictMonoProdPermEquivInjective K (WaveletMode n)).summable_iff).mp <|
      hProd.congr fun p ↦ by
        change rdmTerm Ψ hLe x y p.1.1 =
          rdmTerm Ψ hLe x y (Matrix.strictMonoProdPermEquivInjective K (WaveletMode n) p).1
        rw [happly p, rdmTerm_comp_perm]
  have hInj_tsum :
      (∑' R : {R : Fin K → WaveletMode n // P R}, rdmTerm Ψ hLe x y R.1) =
        ((K.factorial : ℂ) *
          ∑' R : {R : Fin K → WaveletMode n // StrictMono R}, rdmTerm Ψ hLe x y R.1) := by
    rw [← (Matrix.strictMonoProdPermEquivInjective K (WaveletMode n)).tsum_eq]
    have hcongr : (∑' p : {R : Fin K → WaveletMode n // StrictMono R} × Equiv.Perm (Fin K),
          rdmTerm Ψ hLe x y
            (Matrix.strictMonoProdPermEquivInjective K (WaveletMode n) p).1) =
        ∑' p : {R : Fin K → WaveletMode n // StrictMono R} × Equiv.Perm (Fin K),
          rdmTerm Ψ hLe x y p.1.1 := tsum_congr fun p ↦ by
      rw [happly p, rdmTerm_comp_perm]
    rw [hcongr, hProd.tsum_prod]
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, tsum_mul_left]
  rw [← hInj_tsum]
  refine tsum_subtype_eq_of_support_subset (s := {R | P R}) fun R hne ↦ ?_
  by_contra hP
  apply hne
  have hni_x : ¬ Function.Injective (appendModes hLe x R) := fun hi ↦
    hP ((appendModes_injective_iff hLe x R).mp hi).2.1
  rw [rdmTerm_def, slaterModeVec_eq_zero_of_not_injective hni_x, inner_zero_left, zero_mul]

/-! ### 3. Permutation Factorizations on `Fin N` -/

private def sumCongrFinEquiv {M N : ℕ} (hLe : M ≤ N) : Fin M ⊕ Fin (N - M) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hLe))

private def embedHeadPerm {M N : ℕ} (hLe : M ≤ N) (ρ₀ : Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin N) :=
  (sumCongrFinEquiv hLe).permCongr (Equiv.sumCongr ρ₀ (Equiv.refl (Fin (N - M))))

private lemma sign_embedHeadPerm {M N : ℕ} (hLe : M ≤ N) (ρ₀ : Equiv.Perm (Fin M)) :
    Equiv.Perm.sign (embedHeadPerm hLe ρ₀) = Equiv.Perm.sign ρ₀ := by
  simp [embedHeadPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma embedHeadPerm_injective {M N : ℕ} (hLe : M ≤ N) :
    Function.Injective (embedHeadPerm hLe) := fun ρ₁ ρ₂ h ↦ Equiv.ext fun i ↦ by
  have hi := congrArg (fun τ : Equiv.Perm (Fin N) ↦
    (sumCongrFinEquiv hLe).symm (τ (sumCongrFinEquiv hLe (Sum.inl i)))) h
  simp only [embedHeadPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.sumCongr_apply, Sum.map_inl] at hi
  exact Sum.inl.inj hi

private lemma perm_fixes_tail_iff {M N : ℕ} (hLe : M ≤ N) (ρ : Equiv.Perm (Fin N)) :
    (∀ j : Fin (N - M), ρ (sumCongrFinEquiv hLe (Sum.inr j)) =
      sumCongrFinEquiv hLe (Sum.inr j)) ↔
      ∃ ρ₀ : Equiv.Perm (Fin M), ρ = embedHeadPerm hLe ρ₀ := by
  constructor
  · intro hfix
    let e := sumCongrFinEquiv hLe
    let g := (e.trans ρ).trans e.symm
    have hginr : ∀ j : Fin (N - M), g (Sum.inr j) = Sum.inr j := fun j ↦ by
      simp [g, e, hfix j]
    have hginl : ∀ i : Fin M, ∃ i' : Fin M, g (Sum.inl i) = Sum.inl i' := fun i ↦ by
      rcases hx : g (Sum.inl i) with i' | j'
      · exact ⟨i', rfl⟩
      · have heq : g (Sum.inl i) = g (Sum.inr j') := hx.trans (hginr j').symm
        exact absurd (g.injective heq) Sum.inl_ne_inr
    let fFun : Fin M → Fin M := fun i ↦ Classical.choose (hginl i)
    have hfFun : ∀ i : Fin M, g (Sum.inl i) = Sum.inl (fFun i) := fun i ↦
      Classical.choose_spec (hginl i)
    have hf_inj : Function.Injective fFun := fun i₁ i₂ h ↦ Sum.inl.inj (g.injective <| by
      rw [hfFun i₁, hfFun i₂, h])
    let ρ₀ : Equiv.Perm (Fin M) := Equiv.ofBijective fFun (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨ρ₀, ?_⟩
    apply Equiv.ext
    intro k
    obtain ⟨s, rfl⟩ := e.surjective k
    cases s with
    | inl i =>
      have h1 : (sumCongrFinEquiv hLe).symm (ρ (sumCongrFinEquiv hLe (Sum.inl i))) =
          Sum.inl (ρ₀ i) := hfFun i
      have h2 := congrArg e h1
      simpa [e, embedHeadPerm] using h2
    | inr j =>
      simpa [e, embedHeadPerm] using hfix j
  · rintro ⟨ρ₀, rfl⟩ j
    simp [embedHeadPerm]

private def permHeadFiberEquiv {M N : ℕ} (hLe : M ≤ N) {q : Fin M → Fin N}
    (hq : Function.Injective q) :
    {τ : Equiv.Perm (Fin N) // ∀ i : Fin M, τ (sumCongrFinEquiv hLe (Sum.inl i)) = q i} ≃
      Equiv.Perm (Fin (N - M)) := by
  classical
  let e := sumCongrFinEquiv hLe
  let rem : Finset (Fin N) := Finset.univ \ Finset.univ.image q
  have hrem_card : rem.card = N - M := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]
  let f : {a : Fin N // a ∈ rem} ≃ Fin (N - M) := rem.equivFinOfCardEq hrem_card
  have hmem_rem (τ : Equiv.Perm (Fin N))
      (hτ : ∀ i : Fin M, τ (e (Sum.inl i)) = q i) (j : Fin (N - M)) :
      τ (e (Sum.inr j)) ∈ rem := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have heq := τ.injective ((hτ i).trans hi)
    exact Sum.inl_ne_inr (e.injective heq)
  refine
    { toFun := fun τ ↦
        let phi : Fin (N - M) → Fin (N - M) := fun j ↦
          f ⟨τ.1 (e (Sum.inr j)), hmem_rem τ.1 τ.2 j⟩
        have hphi : Function.Injective phi := fun j₁ j₂ h ↦ by
          have := Subtype.ext_iff.mp (f.injective h)
          exact Sum.inr.inj (e.injective (τ.1.injective this))
        Equiv.ofBijective phi (Finite.injective_iff_bijective.mp hphi)
      invFun := fun ψ ↦
        let toFun : Fin N → Fin N := fun k ↦
          match e.symm k with
          | Sum.inl i => q i
          | Sum.inr j => (f.symm (ψ j)).1
        have hto : Function.Injective toFun := fun k₁ k₂ h ↦ e.symm.injective <| by
          cases hs₁ : e.symm k₁ with
          | inl i₁ =>
            cases hs₂ : e.symm k₂ with
            | inl i₂ =>
              simp only [toFun, hs₁, hs₂] at h
              exact congrArg Sum.inl (hq h)
            | inr j₂ =>
              simp only [toFun, hs₁, hs₂] at h
              have hm : (f.symm (ψ j₂)).1 ∈ rem := (f.symm (ψ j₂)).2
              rw [← h] at hm
              simp only [rem, Finset.mem_sdiff, Finset.mem_image] at hm
              exact False.elim (hm.2 ⟨i₁, Finset.mem_univ _, rfl⟩)
          | inr j₁ =>
            cases hs₂ : e.symm k₂ with
            | inl i₂ =>
              simp only [toFun, hs₁, hs₂] at h
              have hm : (f.symm (ψ j₁)).1 ∈ rem := (f.symm (ψ j₁)).2
              rw [h] at hm
              simp only [rem, Finset.mem_sdiff, Finset.mem_image] at hm
              exact False.elim (hm.2 ⟨i₂, Finset.mem_univ _, rfl⟩)
            | inr j₂ =>
              simp only [toFun, hs₁, hs₂] at h
              exact congrArg Sum.inr (ψ.injective (f.symm.injective (Subtype.ext h)))
        let τ : Equiv.Perm (Fin N) :=
          Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hto)
        ⟨τ, fun i ↦ by
          dsimp [τ, toFun]
          rw [e.symm_apply_apply]⟩
      left_inv := fun τ ↦ by
        apply Subtype.ext
        refine Equiv.ext fun k ↦ ?_
        obtain ⟨s, rfl⟩ := e.surjective k
        cases s with
        | inl i =>
          simp only [Equiv.ofBijective_apply, e.symm_apply_apply]
          exact (τ.2 i).symm
        | inr j =>
          simp [Equiv.ofBijective_apply]
      right_inv := fun ψ ↦ by
        refine Equiv.ext fun j ↦ ?_
        simp [Equiv.ofBijective_apply] }

private lemma sum_perm_head_eq_factorial_mul {M N : ℕ} (hLe : M ≤ N) (g : (Fin M → Fin N) → ℂ)
    (hg_zero : ∀ q : Fin M → Fin N, ¬ Function.Injective q → g q = 0) :
    (∑ τ : Equiv.Perm (Fin N), g (fun i ↦ τ (sumCongrFinEquiv hLe (Sum.inl i)))) =
      ((N - M).factorial : ℂ) * ∑ q : Fin M → Fin N, g q := by
  classical
  let proj : Equiv.Perm (Fin N) → (Fin M → Fin N) :=
    fun τ i ↦ τ (sumCongrFinEquiv hLe (Sum.inl i))
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin N))) proj
    (fun τ ↦ g (proj τ))]
  have hfib (q : Fin M → Fin N) :
      (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin N) ↦ proj τ = q), g (proj τ)) =
        ((N - M).factorial : ℂ) * g q := by
    by_cases hq : Function.Injective q
    · have hcard : (Finset.univ.filter fun τ : Equiv.Perm (Fin N) ↦ proj τ = q).card =
          (N - M).factorial := by
        have h1 : (Finset.univ.filter fun τ : Equiv.Perm (Fin N) ↦ proj τ = q).card =
            Fintype.card {τ : Equiv.Perm (Fin N) //
              ∀ i : Fin M, τ (sumCongrFinEquiv hLe (Sum.inl i)) = q i} := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun τ ↦ ⟨τ.1, fun i ↦ congrFun (Finset.mem_filter.mp τ.2).2 i⟩
              invFun := fun τ ↦ ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext τ.2⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [h1, Fintype.card_congr (permHeadFiberEquiv hLe hq), Fintype.card_perm, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun τ hτ ↦ congrArg g (Finset.mem_filter.mp hτ).2,
        Finset.sum_const, hcard, nsmul_eq_mul]
    · rw [hg_zero q hq, mul_zero]
      exact Finset.sum_eq_zero fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2, hg_zero q hq]
  simp_rw [hfib, Finset.mul_sum]

/-! ### 4. Theorem 2 (`\label{theocumul}`, `Eq. 682`) and Two-Box Generalization -/

/-- Determinant summand `det_{i,j} [U(x_i, α_{q_i}) U(y_i, α_{q_j})^*]` appearing in Theorem 2
for an arbitrary single-particle unitary `U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n`. -/
def cumulRDMKernelDet {n M N : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (x y : Fin M → WaveletMode n) (q : Fin M → Fin N) : ℂ :=
  (Matrix.of fun i j : Fin M ↦
    ⟪waveletBasisVec (x i), U (waveletBasisVec (α₀.1 (q i)))⟫_ℂ *
    starRingEnd ℂ ⟪waveletBasisVec (y i), U (waveletBasisVec (α₀.1 (q j)))⟫_ℂ).det

theorem cumulRDMKernelDet_def {n M N : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (x y : Fin M → WaveletMode n) (q : Fin M → Fin N) :
    cumulRDMKernelDet U α₀ x y q =
      (Matrix.of fun i j : Fin M ↦
        ⟪waveletBasisVec (x i), U (waveletBasisVec (α₀.1 (q i)))⟫_ℂ *
        starRingEnd ℂ ⟪waveletBasisVec (y i), U (waveletBasisVec (α₀.1 (q j)))⟫_ℂ).det := by
  rfl

/-- Repaired Theorem 2 (`Eq. 682`) determinant summand
`det_{i,j} [ψ_t(x_i, α_{q_i}) ψ_t(y_i, α_{q_j})^*]` for `dressedPsi`. -/
def cumulRDMDetTerm (L : ℝ) {n M N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (x y : Fin M → WaveletMode n) (q : Fin M → Fin N) : ℂ :=
  (Matrix.of fun i j : Fin M ↦
    dressedPsi L hL hn hv t (x i) (α₀.1 (q i)) *
    starRingEnd ℂ (dressedPsi L hL hn hv t (y i) (α₀.1 (q j)))).det

theorem cumulRDMDetTerm_def (L : ℝ) {n M N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (x y : Fin M → WaveletMode n) (q : Fin M → Fin N) :
    cumulRDMDetTerm L hL hn hv t α₀ x y q =
      (Matrix.of fun i j : Fin M ↦
        dressedPsi L hL hn hv t (x i) (α₀.1 (q i)) *
        starRingEnd ℂ (dressedPsi L hL hn hv t (y i) (α₀.1 (q j)))).det := by
  rfl

private lemma summable_norm_unitary_mul {n : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (a b : WaveletMode n) :
    Summable fun w : WaveletMode n ↦
      ‖⟪waveletBasisVec w, U (waveletBasisVec a)⟫_ℂ *
        starRingEnd ℂ ⟪waveletBasisVec w, U (waveletBasisVec b)⟫_ℂ‖ := by
  have hsq (z : WaveletMode n) :
      Summable fun w : WaveletMode n ↦ ‖⟪waveletBasisVec w, U (waveletBasisVec z)⟫_ℂ‖ ^ 2 := by
    have hmem := lp.memℓp (U (waveletBasisVec z))
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
    refine hmem.congr fun w ↦ ?_
    simp [ENNReal.toReal_ofNat]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun w ↦ ?_)
    (((hsq a).add (hsq b)).div_const 2)
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖⟪waveletBasisVec w, U (waveletBasisVec a)⟫_ℂ‖ -
    ‖⟪waveletBasisVec w, U (waveletBasisVec b)⟫_ℂ‖)]

private lemma tsum_unitary_mul {n : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (a b : WaveletMode n) :
    (∑' w : WaveletMode n,
      ⟪waveletBasisVec w, U (waveletBasisVec a)⟫_ℂ *
        starRingEnd ℂ ⟪waveletBasisVec w, U (waveletBasisVec b)⟫_ℂ) =
      if a = b then 1 else 0 := by
  have hip : ⟪U (waveletBasisVec b), U (waveletBasisVec a)⟫_ℂ = if a = b then 1 else 0 := by
    rw [U.inner_map_map, inner_waveletBasisVec_left, waveletBasisVec_apply]
    by_cases h : a = b <;> simp [h, eq_comm]
  rw [← hip, lp.inner_eq_tsum]
  exact tsum_congr fun w ↦ by
    rw [RCLike.inner_apply', inner_waveletBasisVec_left, inner_waveletBasisVec_left, mul_comm]

private lemma cumulRDMKernelDet_eq_zero_of_not_injective {n M N : ℕ}
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (x y : Fin M → WaveletMode n) {q : Fin M → Fin N} (hq : ¬ Function.Injective q) :
    cumulRDMKernelDet U α₀ x y q = 0 := by
  rw [Function.not_injective_iff] at hq
  obtain ⟨j₁, j₂, hj, hne⟩ := hq
  rw [cumulRDMKernelDet_def]
  exact Matrix.det_zero_of_column_eq hne fun i ↦ by simp [Matrix.of_apply, hj]

private def unitaryMat {n : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (w z : WaveletMode n) : ℂ :=
  ⟪waveletBasisVec w, U (waveletBasisVec z)⟫_ℂ

private def rdmPermTerm {n M N : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) (hLe : M ≤ N)
    (x y : Fin M → WaveletMode n) (p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N))
    (R : Fin (N - M) → WaveletMode n) : ℂ :=
  (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
    (∏ i : Fin M, unitaryMat U (x i) (α₀.1 (p.1 (sumCongrFinEquiv hLe (Sum.inl i)))) *
      starRingEnd ℂ
        (unitaryMat U (y i) (α₀.1 (p.2 (sumCongrFinEquiv hLe (Sum.inl i))))))) *
    ∏ j : Fin (N - M), unitaryMat U (R j) (α₀.1 (p.1 (sumCongrFinEquiv hLe (Sum.inr j)))) *
      starRingEnd ℂ
        (unitaryMat U (R j) (α₀.1 (p.2 (sumCongrFinEquiv hLe (Sum.inr j)))))

private lemma summable_rdmPermTerm {n M N : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) (hLe : M ≤ N)
    (x y : Fin M → WaveletMode n) (p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) :
    Summable (rdmPermTerm U α₀ hLe x y p) := by
  let f : Fin (N - M) → WaveletMode n → ℂ := fun j w ↦
    unitaryMat U w (α₀.1 (p.1 (sumCongrFinEquiv hLe (Sum.inr j)))) *
      starRingEnd ℂ (unitaryMat U w (α₀.1 (p.2 (sumCongrFinEquiv hLe (Sum.inr j)))))
  have hf (j : Fin (N - M)) : Summable fun w : WaveletMode n ↦ ‖f j w‖ :=
    summable_norm_unitary_mul U _ _
  have hprod : Summable (fun R : Fin (N - M) → WaveletMode n ↦
      (((Equiv.Perm.sign p.1 : ℤ) : ℂ) * ((Equiv.Perm.sign p.2 : ℤ) : ℂ) *
        (∏ i : Fin M, unitaryMat U (x i) (α₀.1 (p.1 (sumCongrFinEquiv hLe (Sum.inl i)))) *
          starRingEnd ℂ
            (unitaryMat U (y i) (α₀.1 (p.2 (sumCongrFinEquiv hLe (Sum.inl i))))))) *
      ∏ j : Fin (N - M), f j (R j)) :=
    (summable_prod_pi_fin f hf).mul_left _
  exact hprod

private lemma rdmTerm_eq_sum_rdmPermTerm {n M N : ℕ}
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) (hLe : M ≤ N)
    (x y : Fin M → WaveletMode n) (R : Fin (N - M) → WaveletMode n) :
    rdmTerm (slaterMapEquiv U (slaterBasis n N α₀)) hLe x y R =
      ∑ p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N), rdmPermTerm U α₀ hLe x y p R := by
  classical
  let e := sumCongrFinEquiv hLe
  rw [rdmTerm_def, inner_slaterModeVec_slaterMapEquiv_basis,
    inner_slaterModeVec_slaterMapEquiv_basis]
  change (Matrix.of fun i j : Fin N ↦ unitaryMat U (appendModes hLe x R i) (α₀.1 j)).det *
      starRingEnd ℂ
        (Matrix.of fun i j : Fin N ↦ unitaryMat U (appendModes hLe y R i) (α₀.1 j)).det = _
  have hdet (z : Fin M → WaveletMode n) :
      (Matrix.of fun i j : Fin N ↦ unitaryMat U (appendModes hLe z R i) (α₀.1 j)).det =
        ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ k : Fin N, unitaryMat U (appendModes hLe z R k) (α₀.1 (τ k)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  have hsplit (z : Fin M → WaveletMode n) (τ : Equiv.Perm (Fin N)) :
      (∏ k : Fin N, unitaryMat U (appendModes hLe z R k) (α₀.1 (τ k))) =
        (∏ i : Fin M, unitaryMat U (z i) (α₀.1 (τ (e (Sum.inl i))))) *
          ∏ j : Fin (N - M), unitaryMat U (R j) (α₀.1 (τ (e (Sum.inr j)))) := by
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [e, sumCongrFinEquiv, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finCongr_apply, appendModes_castAdd]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [e, sumCongrFinEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finCongr_apply, appendModes_natAdd]
  have hsplit_conj (z : Fin M → WaveletMode n) (τ : Equiv.Perm (Fin N)) :
      (∏ k : Fin N, starRingEnd ℂ (unitaryMat U (appendModes hLe z R k) (α₀.1 (τ k)))) =
        (∏ i : Fin M, starRingEnd ℂ (unitaryMat U (z i) (α₀.1 (τ (e (Sum.inl i)))))) *
          ∏ j : Fin (N - M),
            starRingEnd ℂ (unitaryMat U (R j) (α₀.1 (τ (e (Sum.inr j))))) := by
    simp_rw [← map_prod, hsplit z τ, map_mul]
  rw [hdet x, hdet y, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_mul, map_intCast, map_prod]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hsplit x p.1, hsplit_conj y p.2]
  have hi :
      (∏ i : Fin M, unitaryMat U (x i) (α₀.1 (p.1 (e (Sum.inl i))))) *
        (∏ i : Fin M,
          starRingEnd ℂ (unitaryMat U (y i) (α₀.1 (p.2 (e (Sum.inl i)))))) =
      ∏ i : Fin M,
        unitaryMat U (x i) (α₀.1 (p.1 (e (Sum.inl i)))) *
          starRingEnd ℂ (unitaryMat U (y i) (α₀.1 (p.2 (e (Sum.inl i))))) :=
    Finset.prod_mul_distrib.symm
  have hj :
      (∏ j : Fin (N - M), unitaryMat U (R j) (α₀.1 (p.1 (e (Sum.inr j))))) *
        (∏ j : Fin (N - M),
          starRingEnd ℂ (unitaryMat U (R j) (α₀.1 (p.2 (e (Sum.inr j)))))) =
      ∏ j : Fin (N - M),
        unitaryMat U (R j) (α₀.1 (p.1 (e (Sum.inr j)))) *
          starRingEnd ℂ (unitaryMat U (R j) (α₀.1 (p.2 (e (Sum.inr j))))) :=
    Finset.prod_mul_distrib.symm
  dsimp [rdmPermTerm]
  rw [← hi, ← hj]
  ring

private lemma tsum_rdmPermTerm_eq {n M N : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α}) (hLe : M ≤ N)
    (x y : Fin M → WaveletMode n) (τ σ : Equiv.Perm (Fin N)) :
    (∑' R : Fin (N - M) → WaveletMode n, rdmPermTerm U α₀ hLe x y (τ, σ) R) =
      (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ i : Fin M, unitaryMat U (x i) (α₀.1 (τ (sumCongrFinEquiv hLe (Sum.inl i)))) *
          starRingEnd ℂ
            (unitaryMat U (y i) (α₀.1 (σ (sumCongrFinEquiv hLe (Sum.inl i))))))) *
        ∏ j : Fin (N - M),
          if τ (sumCongrFinEquiv hLe (Sum.inr j)) = σ (sumCongrFinEquiv hLe (Sum.inr j)) then
            (1 : ℂ) else 0 := by
  let f : Fin (N - M) → WaveletMode n → ℂ := fun j w ↦
    ⟪waveletBasisVec w, U (waveletBasisVec (α₀.1 (τ (sumCongrFinEquiv hLe (Sum.inr j)))))⟫_ℂ *
      starRingEnd ℂ
        ⟪waveletBasisVec w, U (waveletBasisVec (α₀.1 (σ (sumCongrFinEquiv hLe (Sum.inr j)))))⟫_ℂ
  have hf (j : Fin (N - M)) : Summable fun w : WaveletMode n ↦ ‖f j w‖ :=
    summable_norm_unitary_mul U _ _
  change (∑' R : Fin (N - M) → WaveletMode n, _ * ∏ j : Fin (N - M), f j (R j)) = _
  rw [tsum_mul_left, tsum_prod_pi_fin f hf]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [f]
  rw [tsum_unitary_mul]
  by_cases h : τ (sumCongrFinEquiv hLe (Sum.inr j)) = σ (sumCongrFinEquiv hLe (Sum.inr j))
  · simp [h]
  · have h' : α₀.1 (τ (sumCongrFinEquiv hLe (Sum.inr j))) ≠
        α₀.1 (σ (sumCongrFinEquiv hLe (Sum.inr j))) := fun heq ↦ h (α₀.2.injective heq)
    simp [h, h']

private lemma inner_perm_contraction {n M N : ℕ}
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (hLe : M ≤ N) (x y : Fin M → WaveletMode n) (τ : Equiv.Perm (Fin N)) :
    (∑ σ : Equiv.Perm (Fin N),
      (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ i : Fin M, unitaryMat U (x i) (α₀.1 (τ (sumCongrFinEquiv hLe (Sum.inl i)))) *
          starRingEnd ℂ
            (unitaryMat U (y i) (α₀.1 (σ (sumCongrFinEquiv hLe (Sum.inl i))))))) *
        ∏ j : Fin (N - M),
          if τ (sumCongrFinEquiv hLe (Sum.inr j)) = σ (sumCongrFinEquiv hLe (Sum.inr j)) then
            (1 : ℂ) else 0) =
      cumulRDMKernelDet U α₀ x y (fun i ↦ τ (sumCongrFinEquiv hLe (Sum.inl i))) := by
  classical
  let e := sumCongrFinEquiv hLe
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  let P : Equiv.Perm (Fin N) → Prop :=
    fun ρ ↦ ∀ j : Fin (N - M), ρ (e (Sum.inr j)) = e (Sum.inr j)
  have hterm_eq (ρ : Equiv.Perm (Fin N)) :
      (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign (Equiv.mulLeft τ ρ) : ℤ) : ℂ) *
        (∏ i : Fin M, unitaryMat U (x i) (α₀.1 (τ (e (Sum.inl i)))) *
          starRingEnd ℂ
            (unitaryMat U (y i) (α₀.1 (Equiv.mulLeft τ ρ (e (Sum.inl i))))))) *
        (∏ j : Fin (N - M),
          if τ (e (Sum.inr j)) = Equiv.mulLeft τ ρ (e (Sum.inr j)) then (1 : ℂ) else 0) =
      if P ρ then
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          ∏ i : Fin M, unitaryMat U (x i) (α₀.1 (τ (e (Sum.inl i)))) *
            starRingEnd ℂ (unitaryMat U (y i) (α₀.1 (τ (ρ (e (Sum.inl i))))))
      else 0 := by
    change (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign (τ * ρ) : ℤ) : ℂ) *
        (∏ i : Fin M, unitaryMat U (x i) (α₀.1 (τ (e (Sum.inl i)))) *
          starRingEnd ℂ (unitaryMat U (y i) (α₀.1 ((τ * ρ) (e (Sum.inl i))))))) *
        (∏ j : Fin (N - M),
          if τ (e (Sum.inr j)) = (τ * ρ) (e (Sum.inr j)) then (1 : ℂ) else 0) = _
    have hsign : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign (τ * ρ) : ℤ) : ℂ) =
        ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
      rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, sign_cast_sq, one_mul]
    have hprod_ind :
        (∏ j : Fin (N - M), if τ (e (Sum.inr j)) = (τ * ρ) (e (Sum.inr j)) then (1 : ℂ) else 0) =
          if P ρ then 1 else 0 := by
      by_cases hP : P ρ
      · rw [ite_eq_left hP]
        exact Finset.prod_eq_one fun j _ ↦ by
          rw [Equiv.Perm.mul_apply, hP j, ite_eq_left rfl]
      · rw [ite_eq_right hP]
        have hex : ∃ j₀ : Fin (N - M), ρ (e (Sum.inr j₀)) ≠ e (Sum.inr j₀) := by
          by_contra hall; apply hP; intro j; by_contra hne; exact hall ⟨j, hne⟩
        obtain ⟨j₀, hj₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) <|
          ite_eq_right fun heq ↦ hj₀ (τ.injective heq).symm
    rw [hsign, hprod_ind, Equiv.Perm.coe_mul]
    by_cases hP : P ρ <;> simp [hP]
  rw [Finset.sum_congr rfl fun ρ _ ↦ hterm_eq ρ, ← Finset.sum_filter,
    ← Finset.sum_coe_sort (Finset.univ.filter P)]
  let permEquiv : Equiv.Perm (Fin M) ≃ ↥(Finset.univ.filter P) :=
    { toFun := fun ρ₀ ↦ ⟨embedHeadPerm hLe ρ₀,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (perm_fixes_tail_iff hLe _).mpr ⟨ρ₀, rfl⟩⟩⟩
      invFun := fun ρ ↦
        Classical.choose ((perm_fixes_tail_iff hLe ρ.1).mp (Finset.mem_filter.mp ρ.2).2)
      left_inv := fun ρ₀ ↦ embedHeadPerm_injective hLe <|
        (Classical.choose_spec ((perm_fixes_tail_iff hLe (embedHeadPerm hLe ρ₀)).mp
          ((perm_fixes_tail_iff hLe _).mpr ⟨ρ₀, rfl⟩))).symm
      right_inv := fun ρ ↦ Subtype.ext <|
        (Classical.choose_spec ((perm_fixes_tail_iff hLe ρ.1).mp
          (Finset.mem_filter.mp ρ.2).2)).symm }
  rw [← Fintype.sum_equiv permEquiv
    (fun ρ₀ : Equiv.Perm (Fin M) ↦
      ((Equiv.Perm.sign ρ₀ : ℤ) : ℂ) *
        ∏ i : Fin M, unitaryMat U (x i) (α₀.1 (τ (e (Sum.inl i)))) *
          starRingEnd ℂ (unitaryMat U (y i) (α₀.1 (τ (e (Sum.inl (ρ₀ i)))))))
    _
    (fun ρ₀ ↦ by
      change ((Equiv.Perm.sign ρ₀ : ℤ) : ℂ) * _ =
        ((Equiv.Perm.sign (embedHeadPerm hLe ρ₀) : ℤ) : ℂ) * _
      rw [sign_embedHeadPerm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have happ : embedHeadPerm hLe ρ₀ (e (Sum.inl i)) = e (Sum.inl (ρ₀ i)) := by
        simp [embedHeadPerm, e]
      dsimp [permEquiv]
      rw [happ])]
  rw [cumulRDMKernelDet_def, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun ρ₀ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rfl

/-- **Theorem 2 (`\label{theocumul}`, `Eq. 682`)** for an arbitrary single-particle unitary `U`
and box subset `S : Finset (Fin n)`:
`ρ_S^{cumul}(x, y) = ∑_{q : Fin M → Fin N} det_{i,j}[U(x_i, α_{q_i}) U(y_i, α_{q_j})^*]`. -/
theorem cumulativeRDM_eq_det {n M N : ℕ} (S : Finset (Fin n))
    (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (hLe : M ≤ N) {x y : Fin M → WaveletMode n}
    (hx : ∀ i, (x i).box ∈ S) (hy : ∀ i, (y i).box ∈ S) :
    cumulativeRDM S U α₀ x y = ∑ q : Fin M → Fin N, cumulRDMKernelDet U α₀ x y q := by
  have hfact : ((N - M).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - M))
  have hLHS : ((N - M).factorial : ℂ) * cumulativeRDM S U α₀ x y =
      ∑' R : Fin (N - M) → WaveletMode n,
        rdmTerm (slaterMapEquiv U (slaterBasis n N α₀)) hLe x y R := by
    rw [cumulativeRDM_def, cumulativeRDMState_eq_tsum S _ hLe hx hy]
    exact tsum_strictMono_rdmTerm_eq_tsum_pi _ hLe x y
  have hRHS_tsum :
      (∑' R : Fin (N - M) → WaveletMode n,
          rdmTerm (slaterMapEquiv U (slaterBasis n N α₀)) hLe x y R) =
        ∑ τ : Equiv.Perm (Fin N), ∑ σ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (∏ i : Fin M, unitaryMat U (x i) (α₀.1 (τ (sumCongrFinEquiv hLe (Sum.inl i)))) *
              starRingEnd ℂ
                (unitaryMat U (y i) (α₀.1 (σ (sumCongrFinEquiv hLe (Sum.inl i))))))) *
            ∏ j : Fin (N - M),
              if τ (sumCongrFinEquiv hLe (Sum.inr j)) = σ (sumCongrFinEquiv hLe (Sum.inr j)) then
                (1 : ℂ) else 0 := by
    simp_rw [rdmTerm_eq_sum_rdmPermTerm U α₀ hLe x y]
    rw [Summable.tsum_finsetSum fun p _ ↦ summable_rdmPermTerm U α₀ hLe x y p,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    exact tsum_rdmPermTerm_eq U α₀ hLe x y τ σ
  apply mul_left_cancel₀ hfact
  rw [hLHS, hRHS_tsum]
  simp_rw [inner_perm_contraction U α₀ hLe x y]
  exact sum_perm_head_eq_factorial_mul hLe (cumulRDMKernelDet U α₀ x y)
    fun q hq ↦ cumulRDMKernelDet_eq_zero_of_not_injective U α₀ x y hq

/-- **Theorem 2 (`\label{theocumul}`, `Eq. 682`)**: exact determinant expansion of Granet's
time-evolved cumulative reduced density matrix `evolvedCumulativeRDM`. -/
theorem theorem2_evolvedCumulativeRDM (L : ℝ) {n M N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (S : Finset (Fin n))
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (hLe : M ≤ N) {x y : Fin M → WaveletMode n}
    (hx : ∀ i, (x i).box ∈ S) (hy : ∀ i, (y i).box ∈ S) :
    evolvedCumulativeRDM L hL hn hv t S α₀ x y =
      ∑ q : Fin M → Fin N, cumulRDMDetTerm L hL hn hv t α₀ x y q := by
  rw [evolvedCumulativeRDM_def, cumulativeRDM_eq_det S _ α₀ hLe hx hy]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [cumulRDMKernelDet_def, cumulRDMDetTerm_def, dressedPsi_def]

/-- Single-box (`S = {b}`) specialization of **Theorem 2** (`Eq. 682`). -/
theorem evolvedCumulativeRDM_singleton_eq_det (L : ℝ) {n M N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (b : Fin n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (hLe : M ≤ N) {x y : Fin M → WaveletMode n}
    (hx : ∀ i, (x i).box = b) (hy : ∀ i, (y i).box = b) :
    evolvedCumulativeRDM L hL hn hv t {b} α₀ x y =
      ∑ q : Fin M → Fin N, cumulRDMDetTerm L hL hn hv t α₀ x y q :=
  theorem2_evolvedCumulativeRDM L hL hn hv t {b} α₀ hLe
    (fun i ↦ Finset.mem_singleton.mpr (hx i)) (fun i ↦ Finset.mem_singleton.mpr (hy i))

/-- Two-box (`S = {b₁, b₂}`, `main.tex` L701) specialization of **Theorem 2**. -/
theorem evolvedCumulativeRDM_pair_eq_det (L : ℝ) {n M N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ) (b₁ b₂ : Fin n)
    (α₀ : {α : Fin N → WaveletMode n // StrictMono α})
    (hLe : M ≤ N) {x y : Fin M → WaveletMode n}
    (hx : ∀ i, (x i).box = b₁ ∨ (x i).box = b₂)
    (hy : ∀ i, (y i).box = b₁ ∨ (y i).box = b₂) :
    evolvedCumulativeRDM L hL hn hv t {b₁, b₂} α₀ x y =
      ∑ q : Fin M → Fin N, cumulRDMDetTerm L hL hn hv t α₀ x y q :=
  theorem2_evolvedCumulativeRDM L hL hn hv t {b₁, b₂} α₀ hLe
    (fun i ↦ by simpa [Finset.mem_insert, Finset.mem_singleton] using hx i)
    (fun i ↦ by simpa [Finset.mem_insert, Finset.mem_singleton] using hy i)

end Papers.arxiv_2303_17494

end
