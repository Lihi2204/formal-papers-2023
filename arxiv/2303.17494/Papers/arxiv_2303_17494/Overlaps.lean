module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v1), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.SingleParticleBasis

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Many-Body Wavefunctions and Overlap Determinant (Lemma 1)

Formalizes the many-body hardcore-boson wavefunctions and Lemma 1 of Etienne
Granet, *"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v1`, under standard Lean
axioms:

1. **Symmetry and orthonormality**: bosonic permutation symmetry `eigenstateWave_comp_perm` and
   within-box permutation invariance, plus exact `bosonInner` orthonormality of `eigenstateWave`
   and `waveletStateWave` on `[0, L]^N`.
2. **Lemma 1 (`\label{overlap}`, Eqs. 403, 410, 413)**: exact `N`-particle overlap determinant
   `bosonInner_eigenstateWave_waveletStateWave` with cross-box Girardeau sign
   `(-1) ^ crossBoxPairCount α`, sign-aligned `signedWaveletStateWave`, and particle-number mismatch
   vanishing on `BosonFockSpace`.
3. **Witness and counterexample**: `twoParticle_overlap_ne_zero` and
   `lemma1_unsigned_counterexample` (`N = 2, n = 2, L = 1`).

## Source correspondence

In `main.tex` (`arXiv:2303.17494v1`):
* `\label{chi}` (L234) and `\label{chiwavelet}` (L263): `eigenstateWave_comp_perm`,
  `bosonInner_eigenstateWave`, `bosonInner_waveletStateWave`.
* Lemma 1 `\label{overlap}` (L399–L459): `bosonInner_eigenstateWave_waveletStateWave`,
  `inner_fockEigenstate_fockWaveletState_of_ne`, `lemma1_unsigned_counterexample`.

## Formalization Notes

Under `\prod_{i < j} \mathrm{sign}(x_i - x_j)` in Eqs. (234) and (263), cross-box pairs
`b(\alpha_p) < b(\alpha_q)` satisfy `x_p < x_q` and contribute `\mathrm{sign}(x_p - x_q) = -1` in
L426, yielding `(-1)^{\mathrm{crossBoxPairCount}(\alpha)}` in
`bosonInner_eigenstateWave_waveletStateWave` (refuted without this sign at `N = 2, n = 2, L = 1`
by `lemma1_unsigned_counterexample`).
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2303_17494

/-! ### 1. Many-Body Symmetry and Box-Preserving Permutations (§2.1–§2.2) -/

private lemma girardeauSign_comp_adjSwap {M : ℕ} (i : Fin M) (x : Fin (M + 1) → ℝ) :
    girardeauSign (fun j ↦ x (Equiv.swap i.castSucc i.succ j)) = -girardeauSign x := by
  classical
  let τ : Equiv.Perm (Fin (M + 1)) := Equiv.swap i.castSucc i.succ
  let P := {q : Fin (M + 1) × Fin (M + 1) // q.1 < q.2}
  let p₀ : P := ⟨(i.castSucc, i.succ), i.castSucc_lt_succ⟩
  have hlt : ∀ p : P, p ≠ p₀ → τ p.1.1 < τ p.1.2 := by
    rintro ⟨⟨u, v⟩, huv⟩ hne
    have hne' : ¬ (u = i.castSucc ∧ v = i.succ) := fun h ↦ hne (Subtype.ext (Prod.ext h.1 h.2))
    have hlt_val : u.val < v.val := huv
    have htau : ∀ k : Fin (M + 1), (τ k).val =
        if k = i.castSucc then i.val + 1 else if k = i.succ then i.val else k.val := fun k ↦ by
      dsimp [τ]; rw [Equiv.swap_apply_def]; split_ifs with h1 h2
      · subst h1; rfl
      · subst h2; rfl
      · rfl
    change (τ u).val < (τ v).val
    rw [htau u, htau v]
    have hc1 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    have hcs1 : u = i.castSucc ∨ u = i.succ ∨ (u ≠ i.castSucc ∧ u ≠ i.succ) := by tauto
    have hcs2 : v = i.castSucc ∨ v = i.succ ∨ (v ≠ i.castSucc ∧ v ≠ i.succ) := by tauto
    rcases hcs1 with hu1 | hu2 | ⟨hu1', hu2'⟩ <;> rcases hcs2 with hv1 | hv2 | ⟨hv1', hv2'⟩
    · subst hu1; subst hv1; exact absurd hlt_val (lt_irrefl _)
    · exact absurd ⟨hu1, hv2⟩ hne'
    · subst hu1; simp only [↓reduceIte, hv1', hv2']
      have : i.val + 1 ≠ v.val := fun heq ↦ hv2' (Fin.ext heq.symm)
      have : i.val < v.val := hlt_val
      omega
    · subst hu2; subst hv1
      have : i.val + 1 < i.val := hlt_val
      omega
    · subst hu2; subst hv2; exact absurd hlt_val (lt_irrefl _)
    · subst hu2; simp only [hc1.symm, ↓reduceIte, hv1', hv2']
      have : i.val + 1 < v.val := hlt_val
      omega
    · subst hv1; simp only [hu1', hu2', ↓reduceIte]
      have : u.val < i.val := hlt_val
      omega
    · subst hv2; simp only [hu1', hu2', hc1.symm, ↓reduceIte]
      have : u.val ≠ i.val := fun heq ↦ hu1' (Fin.ext heq)
      have : u.val < i.val + 1 := hlt_val
      omega
    · simp only [hu1', hu2', hv1', hv2', ↓reduceIte]; exact hlt_val
  have hne₀ : ∀ (p : P) (hp : p ≠ p₀), (⟨(τ p.1.1, τ p.1.2), hlt p hp⟩ : P) ≠ p₀ := by
    intro p hp heq
    have h1 := congrArg (fun q : P ↦ q.1.1) heq
    have h2 := congrArg (fun q : P ↦ q.1.2) heq
    dsimp [p₀] at h1 h2
    have hu : p.1.1 = i.succ := by
      have ht := congrArg τ h1
      simpa [τ] using ht
    have hv : p.1.2 = i.castSucc := by
      have ht := congrArg τ h2
      simpa [τ] using ht
    have := p.2; rw [hu, hv] at this; exact absurd this (not_lt_of_gt i.castSucc_lt_succ)
  rw [girardeauSign_def, girardeauSign_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
  have hp₀ : Real.sign (x (τ p₀.1.1) - x (τ p₀.1.2)) = -Real.sign (x p₀.1.1 - x p₀.1.2) := by
    dsimp [p₀, τ]; rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
      show x i.succ - x i.castSucc = -(x i.castSucc - x i.succ) by ring, Real.sign_neg]
  have herase : (∏ p ∈ Finset.univ.erase p₀, Real.sign (x (τ p.1.1) - x (τ p.1.2))) =
      ∏ q ∈ Finset.univ.erase p₀, Real.sign (x q.1.1 - x q.1.2) :=
    Finset.prod_bij (fun p hp ↦ ⟨(τ p.1.1, τ p.1.2), hlt p (Finset.mem_erase.mp hp).1⟩)
      (fun p hp ↦ Finset.mem_erase.mpr ⟨hne₀ p (Finset.mem_erase.mp hp).1, Finset.mem_univ _⟩)
      (fun p₁ _ p₂ _ h ↦ Subtype.ext (Prod.ext
        (τ.injective (congrArg (fun q : P ↦ q.1.1) h))
        (τ.injective (congrArg (fun q : P ↦ q.1.2) h))))
      (fun q hq ↦ ⟨⟨(τ q.1.1, τ q.1.2), hlt q (Finset.mem_erase.mp hq).1⟩,
        Finset.mem_erase.mpr ⟨hne₀ q (Finset.mem_erase.mp hq).1, Finset.mem_univ _⟩,
        by ext <;> simp [τ]⟩)
      (fun _ _ ↦ rfl)
  rw [hp₀, herase, neg_mul]

/-- Permuting particle coordinates by `κ ∈ S_N` multiplies `girardeauSign` by `(-1)^κ`. -/
theorem girardeauSign_comp_perm {N : ℕ} (x : Fin N → ℝ) (κ : Equiv.Perm (Fin N)) :
    girardeauSign (fun j ↦ x (κ j)) = (Equiv.Perm.sign κ : ℤ) * girardeauSign x := by
  rcases N with _ | M
  · have hκ : κ = 1 := Subsingleton.elim _ _; subst hκ; simp [girardeauSign_def]
  · have hmem : κ ∈ (⊤ : Submonoid (Equiv.Perm (Fin (M + 1)))) := Submonoid.mem_top κ
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ M] at hmem; revert x
    refine Submonoid.closure_induction (fun g hg x ↦ ?_) (fun x ↦ by simp)
      (fun f g _ _ ihf ihg x ↦ ?_) hmem
    · rcases hg with ⟨i, rfl⟩
      rw [Equiv.Perm.sign_swap i.castSucc_lt_succ.ne, girardeauSign_comp_adjSwap]; simp
    · change girardeauSign (fun j ↦ x (f (g j))) = _
      rw [ihg (fun j ↦ x (f j)), ihf x, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]; ring

private lemma sign_cast_mul_self {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Bosonic permutation symmetry of the `N`-particle hardcore-boson ring eigenstate wavefunction. -/
theorem eigenstateWave_comp_perm (L : ℝ) {N : ℕ} (lam : Fin N → ℝ) (x : Fin N → ℝ)
    (κ : Equiv.Perm (Fin N)) :
    eigenstateWave L lam (fun j ↦ x (κ j)) = eigenstateWave L lam x := by
  rw [eigenstateWave_def, eigenstateWave_def, girardeauSign_comp_perm]
  let pre : ℂ := ((1 / ((N.factorial : ℝ) * L ^ ((N : ℝ) / 2)) : ℝ) : ℂ)
  have hsum :
      (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin N, ((x (κ j) * lam (σ j) : ℝ) : ℂ))) =
        ((Equiv.Perm.sign κ : ℤ) : ℂ) * ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, ((x j * lam (σ j) : ℝ) : ℂ)) := by
    rw [← Fintype.sum_equiv (Equiv.mulRight κ) _ _ fun σ ↦ rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hexp : (∑ j : Fin N, ((x (κ j) * lam ((σ * κ) j) : ℝ) : ℂ)) =
        ∑ j : Fin N, ((x j * lam (σ j) : ℝ) : ℂ) := Fintype.sum_equiv κ _ _ fun _ ↦ rfl
    change ((Equiv.Perm.sign (σ * κ) : ℤ) : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, ((x (κ j) * lam ((σ * κ) j) : ℝ) : ℂ)) = _
    rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, hexp]; ring
  change pre * _ * _ = pre * _ * _
  rw [hsum, Complex.ofReal_mul, Complex.ofReal_intCast]
  linear_combination pre * (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    Complex.exp (Complex.I * ∑ j : Fin N, ((x j * lam (σ j) : ℝ) : ℂ))) *
    (girardeauSign x : ℂ) * sign_cast_mul_self κ

/-- Number of cross-box index pairs `(i, j)` (`i < j`) with `(α i).box ≠ (α j).box`. -/
def crossBoxPairCount {n N : ℕ} (α : Fin N → WaveletMode n) : ℕ :=
  (Finset.univ.filter fun p : {q : Fin N × Fin N // q.1 < q.2} ↦
    (α p.1.1).box ≠ (α p.1.2).box).card

theorem crossBoxPairCount_def {n N : ℕ} (α : Fin N → WaveletMode n) :
    crossBoxPairCount α =
      (Finset.univ.filter fun p : {q : Fin N × Fin N // q.1 < q.2} ↦
        (α p.1.1).box ≠ (α p.1.2).box).card := by rfl

@[simp, grind =]
theorem crossBoxPairCount_apply {n N : ℕ} (α : Fin N → WaveletMode n) :
    crossBoxPairCount α =
      (Finset.univ.filter fun p : {q : Fin N × Fin N // q.1 < q.2} ↦
        (α p.1.1).box ≠ (α p.1.2).box).card := by rfl

private lemma strictMono_box_monotone {n N : ℕ} {α : Fin N → WaveletMode n} (hα : StrictMono α) :
    Monotone fun j ↦ (α j).box := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rcases (WaveletMode.lt_iff _ _).mp (hα hlt) with h | h
    · exact h.le
    · exact h.1.le

private lemma girardeauSign_eq_crossBox_mul_boxGirardeauSign {L : ℝ} (hL : 0 < L) {n N : ℕ}
    {α : Fin N → WaveletMode n} (hmono : Monotone fun j ↦ (α j).box)
    {x : Fin N → ℝ} (hx : ∀ j : Fin N, x j ∈ boxIoo L (α j).box) :
    girardeauSign x = (-1 : ℝ) ^ crossBoxPairCount α * boxGirardeauSign α x := by
  rw [girardeauSign_def, boxGirardeauSign_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : {q : Fin N × Fin N // q.1 < q.2} ↦ (α p.1.1).box = (α p.1.2).box)]
  have hsame :
      (∏ p ∈ Finset.univ.filter
          (fun p : {q : Fin N × Fin N // q.1 < q.2} ↦ (α p.1.1).box = (α p.1.2).box),
          Real.sign (x p.1.1 - x p.1.2)) =
        ∏ q : {q : Fin N × Fin N // q.1 < q.2 ∧ (α q.1).box = (α q.2).box},
          Real.sign (x q.1.1 - x q.1.2) :=
    Finset.prod_bij (fun p hp ↦ ⟨p.1, p.2, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun q :
        {q : Fin N × Fin N // q.1 < q.2 ∧ (α q.1).box = (α q.2).box} ↦ q.1) h))
      (fun q _ ↦ ⟨⟨q.1, q.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcross :
      (∏ p ∈ Finset.univ.filter
          (fun p : {q : Fin N × Fin N // q.1 < q.2} ↦ ¬ (α p.1.1).box = (α p.1.2).box),
          Real.sign (x p.1.1 - x p.1.2)) = (-1 : ℝ) ^ crossBoxPairCount α := by
    have hval : ∀ p ∈ Finset.univ.filter
        (fun p : {q : Fin N × Fin N // q.1 < q.2} ↦ ¬ (α p.1.1).box = (α p.1.2).box),
        Real.sign (x p.1.1 - x p.1.2) = -1 := fun p hp ↦
      Real.sign_of_neg (sub_neg.mpr (box_lt_imp_coord_lt hL
        (lt_of_le_of_ne (hmono p.2.le) (Finset.mem_filter.mp hp).2) (hx p.1.1) (hx p.1.2)))
    rw [Finset.prod_congr rfl hval, Finset.prod_const, crossBoxPairCount_apply]
  rw [hsame, hcross, mul_comm]

private lemma waveletStateWave_comp_boxPerm {L : ℝ} (hL : 0 < L) {n N : ℕ}
    {α : Fin N → WaveletMode n} (hmono : Monotone fun j ↦ (α j).box)
    {τ : Equiv.Perm (Fin N)} (hτ : IsBoxPreservingPerm α τ) (x : Fin N → ℝ) :
    waveletStateWave L α (fun j ↦ x (τ j)) = waveletStateWave L α x := by
  have hτ' := isBoxPreservingPerm_iff.mp hτ
  have hmem_iff : (∀ j : Fin N, x (τ j) ∈ boxIoo L (α j).box) ↔
      ∀ j : Fin N, x j ∈ boxIoo L (α j).box :=
    ⟨fun h j ↦ by
      have hj := h (τ.symm j)
      have ht := hτ' (τ.symm j)
      rw [τ.apply_symm_apply] at hj ht
      rw [ht]; exact hj,
     fun h j ↦ by rw [← hτ' j]; exact h (τ j)⟩
  by_cases hx : ∀ j : Fin N, x j ∈ boxIoo L (α j).box
  · have hxτ := hmem_iff.mpr hx
    rw [waveletStateWave_of_mem L α hxτ, waveletStateWave_of_mem L α hx]
    have hsign : boxGirardeauSign α (fun j ↦ x (τ j)) =
        (Equiv.Perm.sign τ : ℤ) * boxGirardeauSign α x := by
      have h1 := girardeauSign_eq_crossBox_mul_boxGirardeauSign hL hmono hx
      have h2 := girardeauSign_eq_crossBox_mul_boxGirardeauSign hL hmono hxτ
      have hc : ((-1 : ℝ) ^ crossBoxPairCount α) * ((-1 : ℝ) ^ crossBoxPairCount α) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc boxGirardeauSign α (fun j ↦ x (τ j))
          = ((-1 : ℝ) ^ crossBoxPairCount α) * girardeauSign (fun j ↦ x (τ j)) := by
              rw [h2, ← mul_assoc, hc, one_mul]
        _ = (Equiv.Perm.sign τ : ℤ) * (((-1 : ℝ) ^ crossBoxPairCount α) * girardeauSign x) := by
              rw [girardeauSign_comp_perm]; ring
        _ = (Equiv.Perm.sign τ : ℤ) * boxGirardeauSign α x := by
              rw [h1]; linear_combination (Equiv.Perm.sign τ : ℤ) * boxGirardeauSign α x * hc
    let H := Finset.univ.filter (IsBoxPreservingPerm α)
    let pre : ℂ := ((((n : ℝ) ^ ((N : ℝ) / 2) /
      (L ^ ((N : ℝ) / 2) * ∏ b : Fin n, ((boxParticleCount α b).factorial : ℝ)) : ℝ) : ℂ))
    have hsum : (∑ ρ ∈ H, ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin N, ((x (τ j) * modeMomentum L (α (ρ j)) : ℝ) : ℂ))) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∑ σ ∈ H, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin N, ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun σ _ ↦ σ * τ)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, isBoxPreservingPerm_iff.mpr
          fun j ↦ (isBoxPreservingPerm_iff.mp (Finset.mem_filter.mp hσ).2 (τ j)).trans (hτ' j)⟩)
        (fun _ _ _ _ h ↦ mul_right_cancel h)
        (fun ρ hρ ↦ ⟨ρ * τ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isBoxPreservingPerm_iff.mpr fun j ↦ by
            have ht := hτ' (τ.symm j)
            rw [τ.apply_symm_apply] at ht
            exact (isBoxPreservingPerm_iff.mp (Finset.mem_filter.mp hρ).2
              (τ.symm j)).trans ht.symm⟩,
          inv_mul_cancel_right ρ τ⟩)
        (fun σ _ ↦ ?_)).symm
      have hexp : (∑ j : Fin N, ((x (τ j) * modeMomentum L (α ((σ * τ) j)) : ℝ) : ℂ)) =
          ∑ j : Fin N, ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ) :=
        Fintype.sum_equiv τ _ _ fun _ ↦ rfl
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, hexp]; ring
    change pre * (∑ ρ ∈ H, _) * _ = pre * (∑ σ ∈ H, _) * _
    rw [hsum, hsign, Complex.ofReal_mul, Complex.ofReal_intCast]
    linear_combination pre * (∑ σ ∈ H, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      Complex.exp (Complex.I * ∑ j : Fin N, ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ))) *
      (boxGirardeauSign α x : ℂ) * sign_cast_mul_self τ
  · rw [waveletStateWave_of_not_mem L α (mt hmem_iff.mp hx), waveletStateWave_of_not_mem L α hx]

private lemma card_filter_isBoxPreservingPerm {n N : ℕ} (α : Fin N → WaveletMode n) :
    (Finset.univ.filter (IsBoxPreservingPerm α)).card =
      ∏ b : Fin n, (boxParticleCount α b).factorial := by
  let e : {σ : Equiv.Perm (Fin N) // IsBoxPreservingPerm α σ} ≃
      ∀ b : Fin n, Equiv.Perm {j : Fin N // (α j).box = b} :=
    { toFun := fun ⟨σ, hσ⟩ b ↦
        { toFun := fun ⟨j, hj⟩ ↦ ⟨σ j, (isBoxPreservingPerm_iff.mp hσ j).trans hj⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by
            have h1 := isBoxPreservingPerm_iff.mp hσ (σ.symm j)
            rw [σ.apply_symm_apply] at h1; exact h1.symm.trans hj⟩
          left_inv := fun ⟨j, _⟩ ↦ by ext; simp
          right_inv := fun ⟨j, _⟩ ↦ by ext; simp }
      invFun := fun fam ↦
        ⟨{ toFun := fun j ↦ (fam (α j).box ⟨j, rfl⟩).val
           invFun := fun j ↦ ((fam (α j).box).symm ⟨j, rfl⟩).val
           left_inv := fun j ↦ by
             dsimp only
             have hfam : ∀ (b₁ b₂ : Fin n) (hb : b₁ = b₂) (y : {k // (α k).box = b₁}),
                 ((fam b₂).symm ⟨y.1, hb ▸ y.2⟩).1 = ((fam b₁).symm y).1 := by
               rintro b _ rfl y; rfl
             let y := fam (α j).box ⟨j, rfl⟩
             rw [hfam (α j).box (α y.1).box y.2.symm y]
             exact congrArg Subtype.val ((fam (α j).box).symm_apply_apply ⟨j, rfl⟩)
           right_inv := fun j ↦ by
             dsimp only
             have hfam : ∀ (b₁ b₂ : Fin n) (hb : b₁ = b₂) (y : {k // (α k).box = b₁}),
                 ((fam b₂) ⟨y.1, hb ▸ y.2⟩).1 = ((fam b₁) y).1 := by
               rintro b _ rfl y; rfl
             let y := (fam (α j).box).symm ⟨j, rfl⟩
             rw [hfam (α j).box (α y.1).box y.2.symm y]
             exact congrArg Subtype.val ((fam (α j).box).apply_symm_apply ⟨j, rfl⟩) },
         isBoxPreservingPerm_iff.mpr fun j ↦ (fam (α j).box ⟨j, rfl⟩).prop⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext j; rfl
      right_inv := fun fam ↦ by ext b ⟨j, hj⟩; cases hj; rfl }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_pi] at hcard
  refine hcard.trans (Finset.prod_congr rfl fun b _ ↦ ?_)
  rw [Fintype.card_perm, Fintype.card_subtype, boxParticleCount_def]

/-! ### 2. Orthonormality and Many-Body Overlap Determinant (Lemma 1) -/

private lemma ae_coords_ne {N : ℕ} (L : ℝ) :
    ∀ᵐ x : Fin N → ℝ ∂(volume.restrict (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L)),
      ∀ p : {q : Fin N × Fin N // q.1 < q.2}, x p.1.1 ≠ x p.1.2 := by
  refine ae_restrict_of_ae (Filter.eventually_all.mpr fun p ↦ ?_)
  let φ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) p.1.1) -
      (LinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) p.1.2)
  let K : Submodule ℝ (Fin N → ℝ) := LinearMap.ker φ
  have hK_ne : K ≠ ⊤ := fun htop ↦ by
    have hval : φ (Pi.single p.1.1 (1 : ℝ)) = 0 := by
      have : Pi.single p.1.1 (1 : ℝ) ∈ K := by rw [htop]; exact Submodule.mem_top
      exact this
    simp [φ, Pi.single_eq_of_ne p.2.ne.symm] at hval
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_submodule volume K hK_ne)
  rw [Set.mem_ofPred_eq, not_ne_iff] at hx
  exact sub_eq_zero.mpr hx

private lemma ae_girardeauSign_sq_eq_one {N : ℕ} (L : ℝ) :
    ∀ᵐ x : Fin N → ℝ ∂(volume.restrict (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L)),
      girardeauSign x * girardeauSign x = 1 := by
  filter_upwards [ae_coords_ne (N := N) L] with x hx
  rw [girardeauSign_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p _ ↦ ?_
  rcases Real.sign_apply_eq_of_ne_zero _ (sub_ne_zero.mpr (hx p)) with h | h <;> simp [h]

private lemma ae_boxGirardeauSign_sq_eq_one {n N : ℕ} (L : ℝ) (α : Fin N → WaveletMode n) :
    ∀ᵐ x : Fin N → ℝ ∂(volume.restrict (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L)),
      boxGirardeauSign α x * boxGirardeauSign α x = 1 := by
  filter_upwards [ae_coords_ne (N := N) L] with x hx
  rw [boxGirardeauSign_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p _ ↦ ?_
  rcases Real.sign_apply_eq_of_ne_zero _ (sub_ne_zero.mpr (hx ⟨p.1, p.2.1⟩)) with h | h <;> simp [h]

private lemma strictMono_comp_perm_eq_iff' {α : Type*} [LinearOrder α] {N : ℕ}
    {f g : Fin N → α} (hf : StrictMono f) (hg : StrictMono g) (σ₁ σ₂ : Equiv.Perm (Fin N)) :
    (∀ j : Fin N, f (σ₁ j) = g (σ₂ j)) ↔ f = g ∧ σ₁ = σ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hfg, hσ⟩ j ↦ by rw [hfg, hσ]⟩
  let τ : Equiv.Perm (Fin N) := σ₁ * σ₂⁻¹
  have hτ_eq : ∀ k : Fin N, f (τ k) = g k := fun k ↦ by simpa [τ] using h (σ₂⁻¹ k)
  have hτ_one : τ = 1 := by
    by_contra hne
    let S := Finset.univ.filter fun k : Fin N ↦ τ k ≠ k
    have hS : S.Nonempty := by
      by_contra hempty; apply hne; ext k; by_contra hk
      exact Finset.notMem_empty k (Finset.not_nonempty_iff_eq_empty.mp hempty ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun heq ↦ hk (congrArg Fin.val heq)⟩)
    let j := S.min' hS
    have hj_ne : τ j ≠ j := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hmin : ∀ i : Fin N, i < j → τ i = i := fun i hij ↦ by
      by_contra hi
      exact not_le_of_gt hij (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
    have hj_gt : j < τ j := by
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · exact False.elim (hj_ne (τ.injective (hmin (τ j) hlt)))
      · exact hgt
    have hinv_ne : τ.symm j ≠ j := fun heq ↦ hj_ne (by simpa using congrArg τ heq.symm)
    have hj_inv_gt : j < τ.symm j := by
      rcases lt_or_gt_of_ne hinv_ne with hlt | hgt
      · have hm := hmin (τ.symm j) hlt
        rw [τ.apply_symm_apply] at hm
        exact False.elim (hinv_ne hm.symm)
      · exact hgt
    have hgj : g j < g (τ.symm j) := hg hj_inv_gt
    have hfj : f j < f (τ j) := hf hj_gt
    have he1 : f (τ j) = g j := hτ_eq j
    have he2 : f j = g (τ.symm j) :=
      (congrArg f (τ.apply_symm_apply j)).symm.trans (hτ_eq (τ.symm j))
    exact lt_asymm (he1 ▸ hfj) (he2 ▸ hgj)
  exact ⟨funext fun k ↦ by simpa [hτ_one] using hτ_eq k, mul_inv_eq_one.mp hτ_one⟩

private lemma monotone_comp_perm_eq {N n : ℕ} {f g : Fin N → Fin n}
    (hf : Monotone f) (hg : Monotone g) {κ : Equiv.Perm (Fin N)} (h : ∀ j, f j = g (κ j)) :
    f = g := by
  have hle : ∀ {u v : Fin N → Fin n}, Monotone u → Monotone v →
      ∀ ρ : Equiv.Perm (Fin N), (∀ j, u j = v (ρ j)) → ∀ j, v j ≤ u j := by
    intro u v hu hv ρ hρ j
    by_contra hlt; rw [not_le] at hlt
    let Su := Finset.univ.filter fun i : Fin N ↦ u i ≤ u j
    let Sv := Finset.univ.filter fun i : Fin N ↦ v i ≤ u j
    have hcard : Su.card = Sv.card :=
      Finset.card_bij (fun i _ ↦ ρ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hρ i ▸ (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ ρ.injective h)
        (fun k hk ↦ ⟨ρ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hρ (ρ.symm k), ρ.apply_symm_apply]; exact (Finset.mem_filter.mp hk).2⟩,
          ρ.apply_symm_apply k⟩)
    have hc1 : j.val + 1 ≤ Su.card := by
      simpa [Fin.card_Iic] using Finset.card_le_card (s := Finset.Iic j) fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu (Finset.mem_Iic.mp hi)⟩
    have hc2 : Sv.card ≤ j.val := by
      simpa [Fin.card_Iio] using Finset.card_le_card (t := Finset.Iio j) fun i hi ↦
        Finset.mem_Iio.mpr (by
          by_contra hge
          exact not_lt_of_ge (Finset.mem_filter.mp hi).2 (hlt.trans_le (hv (not_lt.mp hge))))
    omega
  ext j
  exact le_antisymm (hle hg hf κ.symm (fun i ↦ by simpa using (h (κ.symm i)).symm) j)
    (hle hf hg κ h j)

private lemma eigenstateWave_eq_sum_prod {L : ℝ} (hL : 0 < L) {N : ℕ} (m : Fin N → ℤ)
    (x : Fin N → ℝ) :
    eigenstateWave L (fun j ↦ ringMomentum L (m j)) x =
      ((1 / (N.factorial : ℝ) : ℝ) : ℂ) *
        (∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ j : Fin N, ringModeFun L (m (σ j)) (x j)) *
        ((girardeauSign x : ℝ) : ℂ) := by
  rw [eigenstateWave_def]
  have hprod : ∀ σ : Equiv.Perm (Fin N), (∏ j : Fin N, ringModeFun L (m (σ j)) (x j)) =
      ((1 / L ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, ((x j * ringMomentum L (m (σ j)) : ℝ) : ℂ)) := by
    intro σ; simp_rw [ringModeFun_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.exp_sum, Finset.mul_sum]; congr 1; rw [← Complex.ofReal_pow]; congr 1
    rw [one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]; ring_nf
  simp_rw [hprod]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  push_cast; ring

private lemma waveletStateWave_eq_sum_prod {L : ℝ} (hL : 0 < L) {n N : ℕ}
    (α : Fin N → WaveletMode n) (x : Fin N → ℝ) :
    waveletStateWave L α x =
      ((1 / ∏ b : Fin n, ((boxParticleCount α b).factorial : ℝ) : ℝ) : ℂ) *
        (∑ σ ∈ Finset.univ.filter (IsBoxPreservingPerm α),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin N, waveletModeFun L (α (σ j)) (x j)) *
        ((boxGirardeauSign α x : ℝ) : ℂ) := by
  classical
  have hprod : ∀ {σ : Equiv.Perm (Fin N)}, IsBoxPreservingPerm α σ →
      (∏ j : Fin N, waveletModeFun L (α (σ j)) (x j)) =
        if ∀ j : Fin N, x j ∈ boxIoo L (α j).box then
          (((n : ℝ) ^ ((N : ℝ) / 2) / L ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ))
        else 0 := fun {σ} hσ ↦ by
    have hσ' := isBoxPreservingPerm_iff.mp hσ
    by_cases hx : ∀ j : Fin N, x j ∈ boxIoo L (α j).box
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
      have hterm : ∀ j : Fin N, waveletModeFun L (α (σ j)) (x j) =
          ((Real.sqrt n / Real.sqrt L : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ)) := fun j ↦
        waveletModeFun_of_mem L (α (σ j)) (by rw [hσ' j]; exact hx j)
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Complex.exp_sum, Finset.mul_sum]; congr 1; rw [← Complex.ofReal_pow]; congr 1
      rw [div_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul hL.le]; ring_nf
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]; push Not at hx; rcases hx with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (waveletModeFun_of_not_mem L (α (σ j₀)) (by rwa [hσ' j₀]))
  by_cases hx : ∀ j : Fin N, x j ∈ boxIoo L (α j).box
  · rw [waveletStateWave_of_mem L α hx]; congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [hprod (Finset.mem_filter.mp hσ).2, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
    push_cast; ring
  · rw [waveletStateWave_of_not_mem L α hx]
    have h0 : (∑ σ ∈ Finset.univ.filter (IsBoxPreservingPerm α),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin N, waveletModeFun L (α (σ j)) (x j)) = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ by
        rw [hprod (Finset.mem_filter.mp hσ).2, ite_eq_right_iff.mpr fun h ↦ (hx h).elim, mul_zero]
    rw [h0, mul_zero, zero_mul]

private lemma integral_sum_prod_conj_mul {L : ℝ} {N : ℕ} {ι₁ ι₂ : Type*}
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (a : ι₁ → ℂ) (b : ι₂ → ℂ)
    (f : ι₁ → Fin N → ℝ → ℂ) (g : ι₂ → Fin N → ℝ → ℂ)
    (hf : ∀ i₁ j, MemLp (f i₁ j) 2 (volume.restrict (Set.Ioc 0 L)))
    (hg : ∀ i₂ j, MemLp (g i₂ j) 2 (volume.restrict (Set.Ioc 0 L))) :
    ∫ x in Set.pi Set.univ (fun _ : Fin N ↦ Set.Ioc 0 L),
      starRingEnd ℂ (∑ i₁ ∈ S₁, a i₁ * ∏ j : Fin N, f i₁ j (x j)) *
        (∑ i₂ ∈ S₂, b i₂ * ∏ j : Fin N, g i₂ j (x j)) =
    ∑ i₁ ∈ S₁, ∑ i₂ ∈ S₂, starRingEnd ℂ (a i₁) * b i₂ *
      ∏ j : Fin N, ∫ y in Set.Ioc 0 L, starRingEnd ℂ (f i₁ j y) * g i₂ j y := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hmeas : (volume : Measure (Fin N → ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L) = Measure.pi (fun _ : Fin N ↦ μ) :=
    Measure.restrict_pi_pi (fun _ : Fin N ↦ volume) (fun _ : Fin N ↦ Set.Ioc 0 L)
  have hterm_int : ∀ i₁ i₂ (j : Fin N),
      Integrable (fun y : ℝ ↦ starRingEnd ℂ (f i₁ j y) * g i₂ j y) μ := fun i₁ i₂ j ↦ by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ((hf i₁ j).toLp _) ((hg i₂ j).toLp _)).congr
      ?_
    filter_upwards [(hf i₁ j).coeFn_toLp, (hg i₂ j).coeFn_toLp] with y hfy hgy
    rw [RCLike.inner_apply', hfy, hgy]
  have hint : ∀ i₁ i₂, Integrable (fun x : Fin N → ℝ ↦
      starRingEnd ℂ (a i₁) * b i₂ *
        ((∏ j : Fin N, starRingEnd ℂ (f i₁ j (x j))) * (∏ j : Fin N, g i₂ j (x j))))
      ((volume : Measure (Fin N → ℝ)).restrict (Set.pi Set.univ fun _ ↦ Set.Ioc 0 L)) := by
    intro i₁ i₂; rw [hmeas]; refine Integrable.const_mul ?_ _
    simp_rw [← Finset.prod_mul_distrib]
    exact MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : Fin N ↦ μ) (f := fun j y ↦ starRingEnd ℂ (f i₁ j y) * g i₂ j y)
      (hterm_int i₁ i₂)
  have hexpand : ∀ x : Fin N → ℝ,
      starRingEnd ℂ (∑ i₁ ∈ S₁, a i₁ * ∏ j : Fin N, f i₁ j (x j)) *
        (∑ i₂ ∈ S₂, b i₂ * ∏ j : Fin N, g i₂ j (x j)) =
      ∑ i₁ ∈ S₁, ∑ i₂ ∈ S₂, starRingEnd ℂ (a i₁) * b i₂ *
        ((∏ j : Fin N, starRingEnd ℂ (f i₁ j (x j))) * (∏ j : Fin N, g i₂ j (x j))) := fun x ↦ by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [map_mul, map_prod]; ring
  simp_rw [hexpand]
  rw [integral_finsetSum S₁ fun i₁ _ ↦ integrable_finsetSum S₂ fun i₂ _ ↦ hint i₁ i₂]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [integral_finsetSum S₂ fun i₂ _ ↦ hint i₁ i₂]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [integral_const_mul]; congr 1
  change ∫ x, _ ∂((volume : Measure (Fin N → ℝ)).restrict _) = _
  rw [hmeas]; simp_rw [← Finset.prod_mul_distrib]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin N ↦ μ) (fun j y ↦ starRingEnd ℂ (f i₁ j y) * g i₂ j y)

/-- Orthonormality of the `N`-particle hardcore-boson ring eigenstates under `bosonInner`. -/
theorem bosonInner_eigenstateWave {L : ℝ} (hL : 0 < L) {N : ℕ} {m₁ m₂ : Fin N → ℤ}
    (hm₁ : StrictMono m₁) (hm₂ : StrictMono m₂) :
    bosonInner L (eigenstateWave L (fun j ↦ ringMomentum L (m₁ j)))
        (eigenstateWave L (fun j ↦ ringMomentum L (m₂ j))) =
      if m₁ = m₂ then 1 else 0 := by
  rw [bosonInner_def]; simp_rw [eigenstateWave_comp_perm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  let c : ℂ := ((1 / (N.factorial : ℝ) : ℝ) : ℂ)
  have hae : (fun x : Fin N → ℝ ↦
      starRingEnd ℂ (eigenstateWave L (fun j ↦ ringMomentum L (m₁ j)) x) *
        eigenstateWave L (fun j ↦ ringMomentum L (m₂ j)) x) =ᵐ[
      volume.restrict (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L)]
      fun x ↦ c ^ 2 * (starRingEnd ℂ
        (∑ σ₁ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
          ∏ j : Fin N, ringModeFun L (m₁ (σ₁ j)) (x j)) *
        (∑ σ₂ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
          ∏ j : Fin N, ringModeFun L (m₂ (σ₂ j)) (x j))) := by
    filter_upwards [ae_girardeauSign_sq_eq_one (N := N) L] with x hgs
    rw [eigenstateWave_eq_sum_prod hL m₁ x, eigenstateWave_eq_sum_prod hL m₂ x,
      map_mul, map_mul, Complex.conj_ofReal]
    have hgsC : ((girardeauSign x : ℝ) : ℂ) * ((girardeauSign x : ℝ) : ℂ) = 1 := mod_cast hgs
    change c * _ * _ * (c * _ * _) = _
    have hcc : starRingEnd ℂ c = c := Complex.conj_ofReal _
    change (c : ℂ) * _ * _ * ((c : ℂ) * _ * _) = _
    dsimp [c]; rw [Complex.conj_ofReal]
    linear_combination c * c * starRingEnd ℂ
      (∑ σ₁ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
        ∏ j : Fin N, ringModeFun L (m₁ (σ₁ j)) (x j)) *
      (∑ σ₂ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
        ∏ j : Fin N, ringModeFun L (m₂ (σ₂ j)) (x j)) * hgsC
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sum_prod_conj_mul Finset.univ Finset.univ _ _ _ _
      (fun _ _ ↦ memLp_ringModeFun L _) (fun _ _ ↦ memLp_ringModeFun L _)]
  simp_rw [map_intCast, integral_conj_ringModeFun_mul_ringModeFun hL]
  have hinner : ∀ σ₁ : Equiv.Perm (Fin N),
      (∑ σ₂ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
        ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
        ∏ j : Fin N, if m₁ (σ₁ j) = m₂ (σ₂ j) then (1 : ℂ) else 0) =
      if m₁ = m₂ then 1 else 0 := fun σ₁ ↦ by
    have hterm : ∀ σ₂ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
          (∏ j : Fin N, if m₁ (σ₁ j) = m₂ (σ₂ j) then (1 : ℂ) else 0) =
        if m₁ = m₂ ∧ σ₁ = σ₂ then 1 else 0 := fun σ₂ ↦ by
      by_cases hall : ∀ j, m₁ (σ₁ j) = m₂ (σ₂ j)
      · rcases (strictMono_comp_perm_eq_iff' hm₁ hm₂ σ₁ σ₂).mp hall with ⟨rfl, rfl⟩
        simp [sign_cast_mul_self σ₁]
      · have hnot : ¬ (m₁ = m₂ ∧ σ₁ = σ₂) := fun h ↦
          hall ((strictMono_comp_perm_eq_iff' hm₁ hm₂ σ₁ σ₂).mpr h)
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
        push Not at hall; rcases hall with ⟨j₀, hj₀⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
    simp_rw [hterm]; by_cases hm : m₁ = m₂ <;> simp [hm]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  by_cases hm : m₁ = m₂
  · subst hm; dsimp [c]; push_cast; field_simp [hfac]
  · simp [hm]

/-- Orthonormality of the `N`-particle box-localized wavelet states under `bosonInner`. -/
theorem bosonInner_waveletStateWave {L : ℝ} (hL : 0 < L) {n N : ℕ} (hn : 0 < n)
    {α β : Fin N → WaveletMode n} (hα : StrictMono α) (hβ : StrictMono β) :
    bosonInner L (waveletStateWave L α) (waveletStateWave L β) =
      if α = β then 1 else 0 := by
  rw [bosonInner_def]
  have hmonoα := strictMono_box_monotone hα
  have hmonoβ := strictMono_box_monotone hβ
  by_cases hboxes : (fun j ↦ (α j).box) = fun j ↦ (β j).box
  · have hperm : ∀ κ : Equiv.Perm (Fin N),
        ∫ x in Set.pi Set.univ (fun _ : Fin N ↦ Set.Ioc 0 L),
          starRingEnd ℂ (waveletStateWave L α (fun j ↦ x (κ j))) * waveletStateWave L β x =
        if IsBoxPreservingPerm α κ then
          ∫ x in Set.pi Set.univ (fun _ : Fin N ↦ Set.Ioc 0 L),
            starRingEnd ℂ (waveletStateWave L α x) * waveletStateWave L β x
        else 0 := fun κ ↦ by
      by_cases hκ : IsBoxPreservingPerm α κ
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hκ).elim]
        simp_rw [waveletStateWave_comp_boxPerm hL hmonoα hκ]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hκ h).elim]
        rw [isBoxPreservingPerm_iff] at hκ; push Not at hκ; rcases hκ with ⟨j₀, hj₀⟩
        have hb : (α (κ j₀)).box = (β (κ j₀)).box := congrFun hboxes (κ j₀)
        have hdisj := disjoint_boxIoo_of_ne hL (hb ▸ hj₀)
        have hzero : ∀ x : Fin N → ℝ,
            starRingEnd ℂ (waveletStateWave L α (fun j ↦ x (κ j))) * waveletStateWave L β x =
              0 := fun x ↦ by
          by_cases hxβ : ∀ j, x j ∈ boxIoo L (β j).box
          · rw [waveletStateWave_of_not_mem L α (fun h ↦
              Set.disjoint_left.mp hdisj (hxβ (κ j₀)) (h j₀)),
              map_zero, zero_mul]
          · rw [waveletStateWave_of_not_mem L β hxβ, mul_zero]
        simp [hzero]
    simp_rw [hperm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_filter_isBoxPreservingPerm]
    let P_fac : ℝ := ∏ b : Fin n, ((boxParticleCount α b).factorial : ℝ)
    let c : ℂ := ((1 / P_fac : ℝ) : ℂ)
    let H := Finset.univ.filter (IsBoxPreservingPerm α)
    have hPβ : (∏ b : Fin n, ((boxParticleCount β b).factorial : ℝ)) = P_fac := by
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [boxParticleCount_def, boxParticleCount_def]; congr 2; congr 1; ext j
      simp [congrFun hboxes j]
    have hHβ : Finset.univ.filter (IsBoxPreservingPerm β) = H := by
      ext σ; simp [H, isBoxPreservingPerm_iff, congrFun hboxes]
    have hbgsβ : ∀ x, boxGirardeauSign β x = boxGirardeauSign α x := fun x ↦ by
      rw [boxGirardeauSign_def, boxGirardeauSign_def]
      exact Finset.prod_bij
        (fun p _ ↦ ⟨p.1, p.2.1,
          (congrFun hboxes p.1.1).trans (p.2.2.trans (congrFun hboxes p.1.2).symm)⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ _ p₂ _ h ↦ Subtype.ext (congrArg (fun q :
          {q : Fin N × Fin N // q.1 < q.2 ∧ (α q.1).box = (α q.2).box} ↦ q.1) h))
        (fun q _ ↦ ⟨⟨q.1, q.2.1,
          (congrFun hboxes q.1.1).symm.trans (q.2.2.trans (congrFun hboxes q.1.2))⟩,
          Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hae : (fun x : Fin N → ℝ ↦
        starRingEnd ℂ (waveletStateWave L α x) * waveletStateWave L β x) =ᵐ[
        volume.restrict (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L)]
        fun x ↦ c ^ 2 * (starRingEnd ℂ
          (∑ σ₁ ∈ H, ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
            ∏ j : Fin N, waveletModeFun L (α (σ₁ j)) (x j)) *
          (∑ σ₂ ∈ H, ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
            ∏ j : Fin N, waveletModeFun L (β (σ₂ j)) (x j))) := by
      filter_upwards [ae_boxGirardeauSign_sq_eq_one L α] with x hbgs
      rw [waveletStateWave_eq_sum_prod hL α x, waveletStateWave_eq_sum_prod hL β x,
        hPβ, hHβ, hbgsβ x]
      change starRingEnd ℂ ((c : ℂ) * _ * _) * ((c : ℂ) * _ * _) = _
      rw [map_mul, map_mul, Complex.conj_ofReal]
      dsimp [c]; rw [Complex.conj_ofReal]
      have hbgsC : ((boxGirardeauSign α x : ℝ) : ℂ) * ((boxGirardeauSign α x : ℝ) : ℂ) = 1 :=
        mod_cast hbgs
      linear_combination c * c * starRingEnd ℂ
        (∑ σ₁ ∈ H, ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) *
          ∏ j : Fin N, waveletModeFun L (α (σ₁ j)) (x j)) *
        (∑ σ₂ ∈ H, ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
          ∏ j : Fin N, waveletModeFun L (β (σ₂ j)) (x j)) * hbgsC
    rw [integral_congr_ae hae, integral_const_mul,
      integral_sum_prod_conj_mul H H _ _ _ _
        (fun _ _ ↦ memLp_waveletModeFun L _) (fun _ _ ↦ memLp_waveletModeFun L _)]
    simp_rw [map_intCast, integral_conj_waveletModeFun_mul_waveletModeFun hL hn]
    have hinner : ∀ σ₁ ∈ H,
        (∑ σ₂ ∈ H, ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
          ∏ j : Fin N, if α (σ₁ j) = β (σ₂ j) then (1 : ℂ) else 0) =
        if α = β then 1 else 0 := fun σ₁ hσ₁ ↦ by
      have hterm : ∀ σ₂ ∈ H,
          ((Equiv.Perm.sign σ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign σ₂ : ℤ) : ℂ) *
            (∏ j : Fin N, if α (σ₁ j) = β (σ₂ j) then (1 : ℂ) else 0) =
          if α = β ∧ σ₁ = σ₂ then 1 else 0 := fun σ₂ _ ↦ by
        by_cases hall : ∀ j, α (σ₁ j) = β (σ₂ j)
        · rcases (strictMono_comp_perm_eq_iff' hα hβ σ₁ σ₂).mp hall with ⟨rfl, rfl⟩
          simp [sign_cast_mul_self σ₁]
        · have hnot : ¬ (α = β ∧ σ₁ = σ₂) := fun h ↦
            hall ((strictMono_comp_perm_eq_iff' hα hβ σ₁ σ₂).mpr h)
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
          push Not at hall; rcases hall with ⟨j₀, hj₀⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
      rw [Finset.sum_congr rfl hterm]; by_cases hab : α = β
      · subst hab; simp [hσ₁]
      · simp [hab]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
      card_filter_isBoxPreservingPerm]
    have hPne : (P_fac : ℂ) ≠ 0 := by
      dsimp [P_fac]; push_cast
      exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    by_cases hab : α = β
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one]
      have hPsq : (P_fac : ℂ) * (c * c) = (P_fac : ℂ)⁻¹ := by
        dsimp [c]; push_cast; field_simp [hPne]
      change ((∏ b : Fin n, (boxParticleCount α b).factorial : ℕ) : ℂ) *
        (c ^ 2 * ((∏ b : Fin n, (boxParticleCount α b).factorial : ℕ) : ℂ)) = 1
      have hPeq : ((∏ b : Fin n, (boxParticleCount α b).factorial : ℕ) : ℂ) = (P_fac : ℂ) := by
        dsimp [P_fac]; push_cast; rfl
      rw [hPeq, sq, ← mul_assoc, hPsq, inv_mul_cancel₀ hPne]
    · simp [hab]
  · have hab : α ≠ β := fun h ↦ hboxes (by rw [h])
    rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
    refine Finset.sum_eq_zero fun κ _ ↦ ?_
    have hκ_ne : ¬ ∀ j : Fin N, (α j).box = (β (κ j)).box := fun h ↦
      hboxes (monotone_comp_perm_eq hmonoα hmonoβ h)
    push Not at hκ_ne; rcases hκ_ne with ⟨j₀, hj₀⟩
    have hdisj := disjoint_boxIoo_of_ne hL hj₀
    have hzero : ∀ x : Fin N → ℝ,
        starRingEnd ℂ (waveletStateWave L α (fun j ↦ x (κ j))) * waveletStateWave L β x = 0 := by
      intro x; by_cases hxβ : ∀ j, x j ∈ boxIoo L (β j).box
      · rw [waveletStateWave_of_not_mem L α (fun h ↦
          Set.disjoint_left.mp hdisj (h j₀) (hxβ (κ j₀))), map_zero, zero_mul]
      · rw [waveletStateWave_of_not_mem L β hxβ, mul_zero]
    simp [hzero]

/-- **Lemma 1 (Overlaps, repaired)**: the `N`-boson inner product between ring eigenstate `|λ⟩`
(`λ_j = ringMomentum L (m j)`) and wavelet state `|ᾱ⟩` (`StrictMono α`) equals
`(-1)^{crossBoxPairCount α}` times `det_{j, k} φ(λ_j, ᾱ_k)`. -/
theorem bosonInner_eigenstateWave_waveletStateWave {L : ℝ} (hL : 0 < L) {n N : ℕ} (hn : 0 < n)
    (m : Fin N → ℤ) {α : Fin N → WaveletMode n} (hα : StrictMono α) :
    bosonInner L (eigenstateWave L (fun j ↦ ringMomentum L (m j))) (waveletStateWave L α) =
      (-1 : ℂ) ^ crossBoxPairCount α *
        (Matrix.of fun j k : Fin N ↦ overlapKernel L (ringMomentum L (m j)) (α k)).det := by
  rw [bosonInner_def]; simp_rw [eigenstateWave_comp_perm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hmono := strictMono_box_monotone hα
  let P_fac : ℝ := ∏ b : Fin n, ((boxParticleCount α b).factorial : ℝ)
  let cR : ℂ := ((1 / (N.factorial : ℝ) : ℝ) : ℂ)
  let cW : ℂ := ((1 / P_fac : ℝ) : ℂ)
  let H := Finset.univ.filter (IsBoxPreservingPerm α)
  have hae : (fun x : Fin N → ℝ ↦
      starRingEnd ℂ (eigenstateWave L (fun j ↦ ringMomentum L (m j)) x) *
        waveletStateWave L α x) =ᵐ[
      volume.restrict (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L)]
      fun x ↦ ((-1 : ℂ) ^ crossBoxPairCount α * cR * cW) *
        (starRingEnd ℂ (∑ ρ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          ∏ j : Fin N, ringModeFun L (m (ρ j)) (x j)) *
        (∑ σ ∈ H, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ j : Fin N, waveletModeFun L (α (σ j)) (x j))) := by
    filter_upwards [ae_boxGirardeauSign_sq_eq_one L α] with x hbgs
    by_cases hx : ∀ j : Fin N, x j ∈ boxIoo L (α j).box
    · rw [eigenstateWave_eq_sum_prod hL m x, waveletStateWave_eq_sum_prod hL α x,
        girardeauSign_eq_crossBox_mul_boxGirardeauSign hL hmono hx]
      change starRingEnd ℂ ((cR : ℂ) * _ * _) * ((cW : ℂ) * _ * _) = _
      rw [map_mul, map_mul, Complex.conj_ofReal]
      dsimp [cR]
      rw [Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one]
      have hbgsC : ((boxGirardeauSign α x : ℝ) : ℂ) * ((boxGirardeauSign α x : ℝ) : ℂ) = 1 :=
        mod_cast hbgs
      linear_combination (-1 : ℂ) ^ crossBoxPairCount α * cR * cW *
        starRingEnd ℂ (∑ ρ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          ∏ j : Fin N, ringModeFun L (m (ρ j)) (x j)) *
        (∑ σ ∈ H, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ j : Fin N, waveletModeFun L (α (σ j)) (x j)) * hbgsC
    · rw [waveletStateWave_of_not_mem L α hx, mul_zero]
      have h0 : (∑ σ ∈ H, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ j : Fin N, waveletModeFun L (α (σ j)) (x j)) = 0 :=
        Finset.sum_eq_zero fun σ hσ ↦ by
          push Not at hx; rcases hx with ⟨j₀, hj₀⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (waveletModeFun_of_not_mem L (α (σ j₀))
            (by rwa [isBoxPreservingPerm_iff.mp (Finset.mem_filter.mp hσ).2 j₀])), mul_zero]
      rw [h0, mul_zero, mul_zero]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sum_prod_conj_mul Finset.univ H _ _ _ _
      (fun _ _ ↦ memLp_ringModeFun L _) (fun _ _ ↦ memLp_waveletModeFun L _)]
  simp_rw [map_intCast, integral_conj_ringModeFun_mul_waveletModeFun hL hn]
  rw [Finset.sum_comm]
  have hσ_det : ∀ σ ∈ H,
      (∑ ρ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ j : Fin N, overlapKernel L (ringMomentum L (m (ρ j))) (α (σ j))) =
      (Matrix.of fun j k : Fin N ↦ overlapKernel L (ringMomentum L (m j)) (α k)).det := by
    intro σ _
    rw [← Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ ↦ rfl, Matrix.det_apply']
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hprod : (∏ j : Fin N, overlapKernel L (ringMomentum L (m ((ρ * σ) j))) (α (σ j))) =
        ∏ k : Fin N, overlapKernel L (ringMomentum L (m (ρ k))) (α k) :=
      Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    change ((Equiv.Perm.sign (ρ * σ) : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ j : Fin N, overlapKernel L (ringMomentum L (m ((ρ * σ) j))) (α (σ j))) = _
    rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, hprod]
    simp only [Matrix.of_apply]
    linear_combination ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
      (∏ k : Fin N, overlapKernel L (ringMomentum L (m (ρ k))) (α k)) * sign_cast_mul_self σ
  rw [Finset.sum_congr rfl hσ_det, Finset.sum_const, nsmul_eq_mul, card_filter_isBoxPreservingPerm]
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hPne : (P_fac : ℂ) ≠ 0 := by
    dsimp [P_fac]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change (N.factorial : ℂ) * ((-1 : ℂ) ^ crossBoxPairCount α * cR * cW *
    (((∏ b : Fin n, (boxParticleCount α b).factorial : ℕ) : ℂ) *
      (Matrix.of fun j k : Fin N ↦ overlapKernel L (ringMomentum L (m j)) (α k)).det)) = _
  have hPeq : ((∏ b : Fin n, (boxParticleCount α b).factorial : ℕ) : ℂ) = (P_fac : ℂ) := by
    dsimp [P_fac]; push_cast; rfl
  rw [hPeq]; dsimp [cR, cW]; push_cast; field_simp [hfac, hPne]

/-- When `crossBoxPairCount α` is even, the unsigned overlap determinant formula holds directly. -/
theorem bosonInner_eigenstateWave_waveletStateWave_of_even {L : ℝ} (hL : 0 < L) {n N : ℕ}
    (hn : 0 < n) (m : Fin N → ℤ) {α : Fin N → WaveletMode n} (hα : StrictMono α)
    (heven : Even (crossBoxPairCount α)) :
    bosonInner L (eigenstateWave L (fun j ↦ ringMomentum L (m j))) (waveletStateWave L α) =
      (Matrix.of fun j k : Fin N ↦ overlapKernel L (ringMomentum L (m j)) (α k)).det := by
  rw [bosonInner_eigenstateWave_waveletStateWave hL hn m hα, heven.neg_one_pow, one_mul]

/-- Sign-adjusted wavelet state wavefunction `(-1)^{crossBoxPairCount α} χ_α` aligning cross-box
Girardeau signs with the global `\prod_{i < j} \mathrm{sign}(x_i - x_j)` convention. -/
def signedWaveletStateWave (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) (x : Fin N → ℝ) : ℂ :=
  (-1 : ℂ) ^ crossBoxPairCount α * waveletStateWave L α x

theorem signedWaveletStateWave_def (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) (x : Fin N → ℝ) :
    signedWaveletStateWave L α x = (-1 : ℂ) ^ crossBoxPairCount α * waveletStateWave L α x := by rfl

@[simp, grind =]
theorem signedWaveletStateWave_apply (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n)
    (x : Fin N → ℝ) :
    signedWaveletStateWave L α x = (-1 : ℂ) ^ crossBoxPairCount α * waveletStateWave L α x := by rfl

/-- Orthonormality of `signedWaveletStateWave` under `bosonInner`. -/
theorem bosonInner_signedWaveletStateWave {L : ℝ} (hL : 0 < L) {n N : ℕ} (hn : 0 < n)
    {α β : Fin N → WaveletMode n} (hα : StrictMono α) (hβ : StrictMono β) :
    bosonInner L (signedWaveletStateWave L α) (signedWaveletStateWave L β) =
      if α = β then 1 else 0 := by
  have hpull : bosonInner L (signedWaveletStateWave L α) (signedWaveletStateWave L β) =
      (-1 : ℂ) ^ crossBoxPairCount α * (-1 : ℂ) ^ crossBoxPairCount β *
        bosonInner L (waveletStateWave L α) (waveletStateWave L β) := by
    rw [bosonInner_def, bosonInner_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ ?_
    simp only [signedWaveletStateWave_apply, map_mul, map_pow, map_neg, map_one]; ring
  rw [hpull, bosonInner_waveletStateWave hL hn hα hβ]
  by_cases hab : α = β
  · subst hab; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · simp [hab]

/-- Unsigned overlap determinant formula for `signedWaveletStateWave`. -/
theorem bosonInner_eigenstateWave_signedWaveletStateWave {L : ℝ} (hL : 0 < L) {n N : ℕ}
    (hn : 0 < n) (m : Fin N → ℤ) {α : Fin N → WaveletMode n} (hα : StrictMono α) :
    bosonInner L (eigenstateWave L (fun j ↦ ringMomentum L (m j))) (signedWaveletStateWave L α) =
      (Matrix.of fun j k : Fin N ↦ overlapKernel L (ringMomentum L (m j)) (α k)).det := by
  have hpull : bosonInner L (eigenstateWave L (fun j ↦ ringMomentum L (m j)))
      (signedWaveletStateWave L α) = (-1 : ℂ) ^ crossBoxPairCount α *
        bosonInner L (eigenstateWave L (fun j ↦ ringMomentum L (m j))) (waveletStateWave L α) := by
    rw [bosonInner_def, bosonInner_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ _ ↦ ?_
    simp only [signedWaveletStateWave_apply]; ring
  rw [hpull, bosonInner_eigenstateWave_waveletStateWave hL hn m hα, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]; norm_num

/-! ### 3. Direct-Sum Bosonic Fock Space and `N = 2` Witness / Counterexample -/

/-- Direct-sum bosonic Fock Hilbert space `⨁_{N ≥ 0} L²((0, L]^N, ℂ)`. -/
abbrev BosonFockSpace (L : ℝ) : Type :=
  lp (fun N : ℕ ↦ Lp ℂ 2 (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L))) 2

private lemma measurable_realSign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma norm_permSign_mul_cexp {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (r : ℝ) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [norm_mul, hs, one_mul, show Complex.I * (r : ℂ) = (r : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma memLp_eigenstateWave (L : ℝ) {N : ℕ} (lam : Fin N → ℝ) :
    MemLp (eigenstateWave L lam) 2
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)) := by
  let pre : ℂ := ((1 / ((N.factorial : ℝ) * L ^ ((N : ℝ) / 2)) : ℝ) : ℂ)
  have hgs_meas : Measurable (girardeauSign (N := N)) := by
    rw [funext girardeauSign_def]
    exact Finset.measurable_prod _ fun p _ ↦
      measurable_realSign.comp ((measurable_pi_apply p.1.1).sub (measurable_pi_apply p.1.2))
  have hmeas : Measurable (eigenstateWave L lam) := by
    rw [funext (eigenstateWave_def L lam)]
    refine (Measurable.const_mul ?_ pre).mul
      (Complex.continuous_ofReal.measurable.comp hgs_meas)
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul ?_ _
    refine Complex.continuous_exp.measurable.comp (Measurable.const_mul ?_ _)
    exact Finset.measurable_sum _ fun j _ ↦
      Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply j).mul_const _)
  refine MemLp.of_bound hmeas.aestronglyMeasurable (‖pre‖ * (N.factorial : ℝ))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [eigenstateWave_def, norm_mul, norm_mul]
  have hgs : ‖((girardeauSign x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, girardeauSign_def, Finset.abs_prod]
    induction (Finset.univ : Finset {q : Fin N × Fin N // q.1 < q.2}) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : |Real.sign (x a.1.1 - x a.1.2)| ≤ 1 := by
        rcases Real.sign_apply_eq (x a.1.1 - x a.1.2) with h | h | h <;> simp [h]
      have hs0 : 0 ≤ ∏ i ∈ s, |Real.sign (x i.1.1 - x i.1.2)| :=
        Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith
  have hsum : ‖∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      Complex.exp (Complex.I * ∑ j : Fin N, ((x j * lam (σ j) : ℝ) : ℂ))‖ ≤ (N.factorial : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ σ : Equiv.Perm (Fin N), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, ((x j * lam (σ j) : ℝ) : ℂ))‖ = 1 := fun σ ↦ by
      rw [← Complex.ofReal_sum]; exact norm_permSign_mul_cexp σ _
    simp_rw [h1]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp
  calc ‖pre‖ * ‖∑ σ : Equiv.Perm (Fin N), _‖ * ‖((girardeauSign x : ℝ) : ℂ)‖
      ≤ ‖pre‖ * (N.factorial : ℝ) * 1 := by gcongr
    _ = ‖pre‖ * (N.factorial : ℝ) := mul_one _

private lemma memLp_waveletStateWave (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) :
    MemLp (waveletStateWave L α) 2
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)) := by
  let P_fac : ℝ := ∏ b : Fin n, ((boxParticleCount α b).factorial : ℝ)
  let pre : ℂ := ((((n : ℝ) ^ ((N : ℝ) / 2) / (L ^ ((N : ℝ) / 2) * P_fac) : ℝ) : ℂ))
  let S : Set (Fin N → ℝ) := Set.pi Set.univ fun j ↦ boxIoo L (α j).box
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun j ↦ measurableSet_boxIoo L (α j).box
  have hbgs_meas : Measurable (boxGirardeauSign α) := by
    rw [funext (boxGirardeauSign_def α)]
    exact Finset.measurable_prod _ fun p _ ↦
      measurable_realSign.comp ((measurable_pi_apply p.1.1).sub (measurable_pi_apply p.1.2))
  let body : (Fin N → ℝ) → ℂ := fun x ↦ pre *
    (∑ σ ∈ Finset.univ.filter (IsBoxPreservingPerm α), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      Complex.exp (Complex.I * ∑ j : Fin N, ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ))) *
    ((boxGirardeauSign α x : ℝ) : ℂ)
  have hbody_meas : Measurable body := by
    refine (Measurable.const_mul ?_ pre).mul
      (Complex.continuous_ofReal.measurable.comp hbgs_meas)
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul ?_ _
    refine Complex.continuous_exp.measurable.comp (Measurable.const_mul ?_ _)
    exact Finset.measurable_sum _ fun j _ ↦
      Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply j).mul_const _)
  have heq : waveletStateWave L α = S.indicator body := by
    ext x; by_cases hx : x ∈ S
    · rw [waveletStateWave_of_mem L α (fun j ↦ hx j (Set.mem_univ j)), Set.indicator_of_mem hx]
    · rw [waveletStateWave_of_not_mem L α (fun h ↦ hx fun j _ ↦ h j), Set.indicator_of_notMem hx]
  rw [heq]
  refine MemLp.of_bound (hbody_meas.indicator hS).aestronglyMeasurable (‖pre‖ * (N.factorial : ℝ))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]; dsimp [body]; rw [norm_mul, norm_mul]
    have hbgs : ‖((boxGirardeauSign α x : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, boxGirardeauSign_def, Finset.abs_prod]
      induction (Finset.univ : Finset {q : Fin N × Fin N // q.1 < q.2 ∧ (α q.1).box = (α q.2).box})
          using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : |Real.sign (x a.1.1 - x a.1.2)| ≤ 1 := by
          rcases Real.sign_apply_eq (x a.1.1 - x a.1.2) with h | h | h <;> simp [h]
        have hs0 : 0 ≤ ∏ i ∈ s, |Real.sign (x i.1.1 - x i.1.2)| :=
          Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith
    have hsum : ‖∑ σ ∈ Finset.univ.filter (IsBoxPreservingPerm α),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin N, ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ))‖ ≤
        (N.factorial : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ σ ∈ Finset.univ.filter (IsBoxPreservingPerm α),
          ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * Complex.exp
            (Complex.I * ∑ j : Fin N, ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ))‖ = 1 :=
        fun σ _ ↦ by rw [← Complex.ofReal_sum]; exact norm_permSign_mul_cexp σ _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_perm.trans (by simp))
    calc ‖pre‖ * ‖∑ σ ∈ Finset.univ.filter (IsBoxPreservingPerm α), _‖ *
          ‖((boxGirardeauSign α x : ℝ) : ℂ)‖
        ≤ ‖pre‖ * (N.factorial : ℝ) * 1 := by gcongr
      _ = ‖pre‖ * (N.factorial : ℝ) := mul_one _
  · rw [Set.indicator_of_notMem hx, norm_zero]; positivity

private lemma memLp_fockEigenstateAux (L : ℝ) {N : ℕ} (m : Fin N → ℤ) :
    MemLp (fun x : Fin N → ℝ ↦ ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) *
      eigenstateWave L (fun j ↦ ringMomentum L (m j)) x) 2
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)) :=
  (memLp_eigenstateWave L _).const_mul _

private lemma measurePreserving_perm {N : ℕ} (L : ℝ) (κ : Equiv.Perm (Fin N)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) κ.symm)
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L))
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)) :=
  measurePreserving_piCongrLeft (fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)) κ.symm

private lemma piCongrLeft_symm_apply {N : ℕ} (κ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) κ.symm x = fun j ↦ x (κ j) := by
  ext j
  change (Equiv.piCongrLeft (fun _ : Fin N ↦ ℝ) κ.symm x) j = x (κ j)
  exact (Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Fin N ↦ ℝ) (e := κ.symm) x j).trans rfl

private lemma memLp_waveletStateWave_perm (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n)
    (κ : Equiv.Perm (Fin N)) :
    MemLp (fun x : Fin N → ℝ ↦ waveletStateWave L α (fun j ↦ x (κ j))) 2
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)) := by
  have hcomp := (memLp_waveletStateWave L α).comp_measurePreserving (measurePreserving_perm L κ)
  have heq : waveletStateWave L α ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) κ.symm =
      fun x : Fin N → ℝ ↦ waveletStateWave L α (fun j ↦ x (κ j)) := by
    funext x; dsimp [Function.comp_def]; rw [piCongrLeft_symm_apply]
  exact heq ▸ hcomp

private lemma memLp_fockWaveletAux (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) :
    MemLp (fun x : Fin N → ℝ ↦ ((1 / Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) *
      ∑ κ : Equiv.Perm (Fin N), waveletStateWave L α (fun j ↦ x (κ j))) 2
      (Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)) :=
  (memLp_finsetSum Finset.univ fun κ _ ↦ memLp_waveletStateWave_perm L α κ).const_mul _

/-- `N`-particle ring eigenstate embedded in sector `N` of `BosonFockSpace L`. -/
def fockEigenstate (L : ℝ) {N : ℕ} (m : Fin N → ℤ) : BosonFockSpace L :=
  lp.single 2 N ((memLp_fockEigenstateAux L m).toLp _)

/-- `N`-particle symmetrized wavelet state embedded in sector `N` of `BosonFockSpace L`. -/
def fockWaveletState (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) : BosonFockSpace L :=
  lp.single 2 N ((memLp_fockWaveletAux L α).toLp _)

/-- Within sector `N`, the `BosonFockSpace` inner product equals `bosonInner`. -/
theorem inner_fockEigenstate_fockWaveletState_eq (L : ℝ) {n N : ℕ}
    (m : Fin N → ℤ) (α : Fin N → WaveletMode n) :
    ⟪fockEigenstate L m, fockWaveletState L α⟫_ℂ =
      bosonInner L (eigenstateWave L (fun j ↦ ringMomentum L (m j))) (waveletStateWave L α) := by
  rw [fockEigenstate, fockWaveletState, lp.inner_single_left]
  simp only [lp.single_apply, Pi.single_eq_same, MeasureTheory.L2.inner_def]
  set μN := Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)
  set f := eigenstateWave L (fun j ↦ ringMomentum L (m j))
  have hae : (fun x : Fin N → ℝ ↦
      ⟪(memLp_fockEigenstateAux L m).toLp _ x, (memLp_fockWaveletAux L α).toLp _ x⟫_ℂ) =ᵐ[μN]
      fun x ↦ ∑ κ : Equiv.Perm (Fin N),
        starRingEnd ℂ (f x) * waveletStateWave L α (fun j ↦ x (κ j)) := by
    filter_upwards [(memLp_fockEigenstateAux L m).coeFn_toLp,
      (memLp_fockWaveletAux L α).coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply', hx1, hx2, map_mul, Complex.conj_ofReal]
    have hs : Real.sqrt (N.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N))).ne'
    have hfac : ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) *
        ((1 / Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; push_cast; field_simp [hs]
    set s1 : ℂ := ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ)
    set s2 : ℂ := ((1 / Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ)
    change s1 * starRingEnd ℂ (f x) *
        (s2 * ∑ κ : Equiv.Perm (Fin N), waveletStateWave L α (fun j ↦ x (κ j))) = _
    rw [mul_assoc s1 (starRingEnd ℂ (f x)), mul_left_comm (starRingEnd ℂ (f x)) s2,
      ← mul_assoc s1 s2, hfac, one_mul, Finset.mul_sum]
  have hint : ∀ κ : Equiv.Perm (Fin N), Integrable (fun x : Fin N → ℝ ↦
      starRingEnd ℂ (f x) * waveletStateWave L α (fun j ↦ x (κ j))) μN := fun κ ↦ by
    have hκ := memLp_waveletStateWave_perm L α κ
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      ((memLp_eigenstateWave L _).toLp f) (hκ.toLp _)).congr ?_
    filter_upwards [(memLp_eigenstateWave L _).coeFn_toLp, hκ.coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply', hx1, hx2]
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun κ _ ↦ hint κ, bosonInner_def]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  let G : (Fin N → ℝ) → ℂ := fun y ↦ starRingEnd ℂ (f y) * waveletStateWave L α y
  have hmp := measurePreserving_perm L κ
  have hcomp : (fun x : Fin N → ℝ ↦
      starRingEnd ℂ (f x) * waveletStateWave L α (fun j ↦ x (κ j))) =
      fun x ↦ G (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) κ.symm x) := by
    funext x; dsimp [G, f]
    rw [piCongrLeft_symm_apply, eigenstateWave_comp_perm L _ x κ]
  rw [hcomp, hmp.integral_comp' G]
  have hmeas : (volume : Measure (Fin N → ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L) = μN :=
    Measure.restrict_pi_pi (fun _ : Fin N ↦ volume) (fun _ : Fin N ↦ Set.Ioc 0 L)
  symm
  change ∫ x in Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L,
      starRingEnd ℂ (f fun j ↦ x (κ j)) * waveletStateWave L α x = ∫ y, G y ∂μN
  simp_rw [f, eigenstateWave_comp_perm]
  change ∫ y, G y ∂((volume : Measure (Fin N → ℝ)).restrict _) = ∫ y, G y ∂μN
  rw [hmeas]

/-- **Particle-number mismatch vanishing (`Lemma 1`, L413)**: in `BosonFockSpace L`, the overlap
between an `N₁`-particle ring eigenstate and an `N₂`-particle wavelet state vanishes whenever
`N₁ ≠ N₂`. -/
theorem inner_fockEigenstate_fockWaveletState_of_ne (L : ℝ) {n N₁ N₂ : ℕ} (hN : N₁ ≠ N₂)
    (m : Fin N₁ → ℤ) (α : Fin N₂ → WaveletMode n) :
    ⟪fockEigenstate L m, fockWaveletState L α⟫_ℂ = 0 := by
  rw [fockEigenstate, fockWaveletState, lp.inner_single_left, lp.single_apply,
    Pi.single_eq_of_ne hN, inner_zero_right]

/-- Within sector `N`, the `BosonFockSpace` inner product of wavelet states equals `bosonInner`. -/
theorem inner_fockWaveletState_eq (L : ℝ) {n N : ℕ} (α β : Fin N → WaveletMode n) :
    ⟪fockWaveletState L α, fockWaveletState L β⟫_ℂ =
      bosonInner L (waveletStateWave L α) (waveletStateWave L β) := by
  rw [fockWaveletState, fockWaveletState, lp.inner_single_left]
  simp only [lp.single_apply, Pi.single_eq_same, MeasureTheory.L2.inner_def]
  set μN := Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)
  set c : ℂ := ((1 / Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ)
  have hae : (fun x : Fin N → ℝ ↦
      ⟪(memLp_fockWaveletAux L α).toLp _ x, (memLp_fockWaveletAux L β).toLp _ x⟫_ℂ) =ᵐ[μN]
      fun x ↦ ∑ κ₁ : Equiv.Perm (Fin N), ∑ κ₂ : Equiv.Perm (Fin N), (c * c) *
        (starRingEnd ℂ (waveletStateWave L α (fun j ↦ x (κ₁ j))) *
          waveletStateWave L β (fun j ↦ x (κ₂ j))) := by
    filter_upwards [(memLp_fockWaveletAux L α).coeFn_toLp,
      (memLp_fockWaveletAux L β).coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply', hx1, hx2, map_mul, Complex.conj_ofReal, map_sum]
    change (c * ∑ κ₁ : Equiv.Perm (Fin N),
        starRingEnd ℂ (waveletStateWave L α fun j ↦ x (κ₁ j))) *
      (c * ∑ κ₂ : Equiv.Perm (Fin N), waveletStateWave L β fun j ↦ x (κ₂ j)) = _
    rw [mul_mul_mul_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hint : ∀ κ₁ κ₂ : Equiv.Perm (Fin N), Integrable (fun x : Fin N → ℝ ↦ (c * c) *
      (starRingEnd ℂ (waveletStateWave L α (fun j ↦ x (κ₁ j))) *
        waveletStateWave L β (fun j ↦ x (κ₂ j)))) μN := fun κ₁ κ₂ ↦ by
    refine Integrable.const_mul ?_ _
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      ((memLp_waveletStateWave_perm L α κ₁).toLp _)
      ((memLp_waveletStateWave_perm L β κ₂).toLp _)).congr ?_
    filter_upwards [(memLp_waveletStateWave_perm L α κ₁).coeFn_toLp,
      (memLp_waveletStateWave_perm L β κ₂).coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply', hx1, hx2]
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun κ₁ _ ↦
      integrable_finsetSum Finset.univ fun κ₂ _ ↦ hint κ₁ κ₂]
  simp_rw [integral_finsetSum Finset.univ fun κ₂ _ ↦ hint _ κ₂, integral_const_mul]
  rw [Finset.sum_comm]
  have hterm (κ₂ : Equiv.Perm (Fin N)) :
      (∑ κ₁ : Equiv.Perm (Fin N), (c * c) * ∫ x : Fin N → ℝ,
        starRingEnd ℂ (waveletStateWave L α (fun j ↦ x (κ₁ j))) *
          waveletStateWave L β (fun j ↦ x (κ₂ j)) ∂μN) =
      (c * c) * bosonInner L (waveletStateWave L α) (waveletStateWave L β) := by
    rw [← Finset.mul_sum]; congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft κ₂), bosonInner_def]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    let G : (Fin N → ℝ) → ℂ := fun y ↦
      starRingEnd ℂ (waveletStateWave L α (fun j ↦ y (κ j))) * waveletStateWave L β y
    have hcomp : (fun x : Fin N → ℝ ↦
        starRingEnd ℂ (waveletStateWave L α (fun j ↦ x (((Equiv.mulLeft κ₂) κ) j))) *
          waveletStateWave L β (fun j ↦ x (κ₂ j))) =
        fun x ↦ G (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) κ₂.symm x) := by
      funext x; dsimp [G]
      rw [piCongrLeft_symm_apply]
    rw [hcomp, (measurePreserving_perm L κ₂).integral_comp' G]
    have hmeas : (volume : Measure (Fin N → ℝ)).restrict
        (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L) = μN :=
      Measure.restrict_pi_pi (fun _ : Fin N ↦ volume) (fun _ : Fin N ↦ Set.Ioc 0 L)
    change ∫ y, G y ∂μN = ∫ x, G x ∂((volume : Measure (Fin N → ℝ)).restrict _)
    rw [hmeas]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hc : (N.factorial : ℂ) * (c * c) = 1 := by
    have hne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    dsimp [c]; rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by positivity),
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (mul_one_div_cancel hne)
  rw [← mul_assoc, hc, one_mul]

/-- Particle-number mismatch vanishing between `fockWaveletState` vectors. -/
theorem inner_fockWaveletState_of_ne (L : ℝ) {n N₁ N₂ : ℕ} (hN : N₁ ≠ N₂)
    (α : Fin N₁ → WaveletMode n) (β : Fin N₂ → WaveletMode n) :
    ⟪fockWaveletState L α, fockWaveletState L β⟫_ℂ = 0 := by
  rw [fockWaveletState, fockWaveletState, lp.inner_single_left, lp.single_apply,
    Pi.single_eq_of_ne hN, inner_zero_right]

/-- Within sector `N`, the `BosonFockSpace` inner product of ring eigenstates equals
`bosonInner`. -/
theorem inner_fockEigenstate_eq (L : ℝ) {N : ℕ} (m₁ m₂ : Fin N → ℤ) :
    ⟪fockEigenstate L m₁, fockEigenstate L m₂⟫_ℂ =
      bosonInner L (eigenstateWave L (fun j ↦ ringMomentum L (m₁ j)))
        (eigenstateWave L (fun j ↦ ringMomentum L (m₂ j))) := by
  rw [fockEigenstate, fockEigenstate, lp.inner_single_left]
  simp only [lp.single_apply, Pi.single_eq_same, MeasureTheory.L2.inner_def]
  set μN := Measure.pi fun _ : Fin N ↦ volume.restrict (Set.Ioc 0 L)
  set f := eigenstateWave L (fun j ↦ ringMomentum L (m₁ j))
  set g := eigenstateWave L (fun j ↦ ringMomentum L (m₂ j))
  set s : ℂ := ((Real.sqrt (N.factorial : ℝ) : ℝ) : ℂ)
  have hae : (fun x : Fin N → ℝ ↦
      ⟪(memLp_fockEigenstateAux L m₁).toLp _ x,
        (memLp_fockEigenstateAux L m₂).toLp _ x⟫_ℂ) =ᵐ[μN]
      fun x ↦ (s * s) * (starRingEnd ℂ (f x) * g x) := by
    filter_upwards [(memLp_fockEigenstateAux L m₁).coeFn_toLp,
      (memLp_fockEigenstateAux L m₂).coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply', hx1, hx2, map_mul, Complex.conj_ofReal]; ring
  rw [integral_congr_ae hae, integral_const_mul, bosonInner_def]
  simp_rw [eigenstateWave_comp_perm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hs : s * s = (N.factorial : ℂ) := by
    dsimp [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N.factorial),
      Complex.ofReal_natCast]
  have hmeas : (volume : Measure (Fin N → ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin N ↦ Set.Ioc 0 L) = μN :=
    Measure.restrict_pi_pi (fun _ : Fin N ↦ volume) (fun _ : Fin N ↦ Set.Ioc 0 L)
  rw [hs]
  change (N.factorial : ℂ) * ∫ y, starRingEnd ℂ (f y) * g y ∂μN =
    (N.factorial : ℂ) * ∫ x, starRingEnd ℂ (f x) * g x
      ∂((volume : Measure (Fin N → ℝ)).restrict _)
  rw [hmeas]

/-- Particle-number mismatch vanishing between `fockEigenstate` vectors. -/
theorem inner_fockEigenstate_of_ne (L : ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≠ N₂)
    (m₁ : Fin N₁ → ℤ) (m₂ : Fin N₂ → ℤ) :
    ⟪fockEigenstate L m₁, fockEigenstate L m₂⟫_ℂ = 0 := by
  rw [fockEigenstate, fockEigenstate, lp.inner_single_left, lp.single_apply,
    Pi.single_eq_of_ne hN, inner_zero_right]

private lemma cexp_half_odd_pi_ne_one {k : ℤ} (hk : ¬ (4 : ℤ) ∣ k) :
    Complex.exp (Complex.I * (k : ℂ) * Real.pi / 2) ≠ 1 := by
  rw [ne_eq, Complex.exp_eq_one_iff]; rintro ⟨m, hm⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (k : ℂ) = ((4 * m : ℤ) : ℂ) := by
    push_cast; apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hpi)
    linear_combination 2 * hm
  exact hk ⟨m, Int.cast_injective h1⟩

/-- Concrete non-vacuous `N = 2` overlap witness (`L = 1, n = 2`, `m = ![0, 1]`,
`α = ![⟨0, 0⟩, ⟨1, 0⟩]`): both `StrictMono` hypotheses hold and the overlap is strictly nonzero. -/
theorem twoParticle_overlap_ne_zero :
    StrictMono (![(0 : ℤ), 1] : Fin 2 → ℤ) ∧
      StrictMono (![(⟨0, 0⟩ : WaveletMode 2), ⟨1, 0⟩] : Fin 2 → WaveletMode 2) ∧
      bosonInner 1 (eigenstateWave 1 (fun j ↦ ringMomentum 1 (![(0 : ℤ), 1] j)))
        (waveletStateWave 1 ![(⟨0, 0⟩ : WaveletMode 2), ⟨1, 0⟩]) ≠ 0 := by
  let m₀ : Fin 2 → ℤ := ![0, 1]
  let α₀ : Fin 2 → WaveletMode 2 := ![⟨0, 0⟩, ⟨1, 0⟩]
  have hm₀ : StrictMono m₀ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [m₀] at hij ⊢
  have hα₀ : StrictMono α₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [α₀, WaveletMode.lt_iff] at hij ⊢
  refine ⟨hm₀, hα₀, ?_⟩
  rw [bosonInner_eigenstateWave_waveletStateWave zero_lt_one (by decide) m₀ hα₀]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  rw [Matrix.det_fin_two]
  simp only [m₀, α₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set lam₀ : ℝ := ringMomentum 1 0
  set lam₁ : ℝ := ringMomentum 1 1
  have hrel : ∀ lam : ℝ, overlapKernel 1 lam (⟨1, 0⟩ : WaveletMode 2) =
      overlapKernel 1 lam (⟨0, 0⟩ : WaveletMode 2) *
        Complex.exp (-Complex.I * (lam : ℂ) / 2) := fun lam ↦ by
    rw [overlapKernel_apply, overlapKernel_apply, modeMomentum_apply, modeMomentum_apply,
      boxIndex_apply, boxIndex_apply]
    simp only [Fin.val_zero, Fin.val_one]
    rw [mul_assoc _ (Complex.exp _), ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hrel lam₁, hrel lam₀]
  have hfac : overlapKernel 1 lam₀ (⟨0, 0⟩ : WaveletMode 2) *
        (overlapKernel 1 lam₁ (⟨0, 0⟩ : WaveletMode 2) *
          Complex.exp (-Complex.I * (lam₁ : ℂ) / 2)) -
      overlapKernel 1 lam₀ (⟨0, 0⟩ : WaveletMode 2) *
        Complex.exp (-Complex.I * (lam₀ : ℂ) / 2) *
        overlapKernel 1 lam₁ (⟨0, 0⟩ : WaveletMode 2) =
      overlapKernel 1 lam₀ (⟨0, 0⟩ : WaveletMode 2) *
        overlapKernel 1 lam₁ (⟨0, 0⟩ : WaveletMode 2) *
        (Complex.exp (-Complex.I * (lam₁ : ℂ) / 2) -
          Complex.exp (-Complex.I * (lam₀ : ℂ) / 2)) := by ring
  rw [hfac]
  have hlam₀ : (lam₀ : ℂ) = Real.pi := by
    dsimp [lam₀]; rw [ringMomentum_apply]; push_cast; ring
  have hlam₁ : (lam₁ : ℂ) = 3 * Real.pi := by
    dsimp [lam₁]; rw [ringMomentum_apply]; push_cast; ring
  have hφ_ne : ∀ (lam : ℝ) (k : ℤ), (lam : ℂ) = (k : ℂ) * Real.pi → k ≠ 0 → ¬ (4 : ℤ) ∣ k →
      overlapKernel 1 lam (⟨0, 0⟩ : WaveletMode 2) ≠ 0 := by
    intro lam k hlam hk0 hk4
    rw [overlapKernel_apply, modeMomentum_apply, boxMomentum_apply, boxIndex_apply]
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, sub_zero, Fin.val_zero,
      zero_add, Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_one, div_one]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
    · exact mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
    · refine div_ne_zero ?_ (by
          rw [hlam]
          exact mul_ne_zero (Int.cast_ne_zero.mpr hk0) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      rw [hlam, sub_ne_zero]; symm
      convert cexp_half_odd_pi_ne_one hk4 using 2; ring
  refine mul_ne_zero (mul_ne_zero
    (hφ_ne lam₀ 1 (by simpa using hlam₀) (by omega) (by omega))
    (hφ_ne lam₁ 3 hlam₁ (by omega) (by omega))) ?_
  rw [sub_ne_zero, ne_eq, Complex.exp_eq_exp_iff_exists_int]
  rintro ⟨m, hm⟩
  rw [hlam₀, hlam₁] at hm
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm' : ((-1 : ℤ) : ℂ) = ((2 * m : ℤ) : ℂ) := by
    push_cast; apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hpi)
    linear_combination hm
  have hz : (-1 : ℤ) = 2 * m := Int.cast_injective hm'
  omega

/-- Genuine counterexample refuting the unsigned determinant formula in Lemma 1 (`main.tex` L403)
on the verbatim wavefunctions `eigenstateWave` (Eq. 234) and `waveletStateWave` (Eq. 263) in the
standing even-`N` sector (`N = 2, n = 2, L = 1`, `StrictMono ![0, 1]`,
`StrictMono ![⟨0, 0⟩, ⟨1, 0⟩]`): `crossBoxPairCount = 1`, so `⟨λ | ᾱ⟩ = -det ≠ det`. -/
theorem lemma1_unsigned_counterexample :
    bosonInner 1 (eigenstateWave 1 (fun j ↦ ringMomentum 1 (![(0 : ℤ), 1] j)))
        (waveletStateWave 1 ![(⟨0, 0⟩ : WaveletMode 2), ⟨1, 0⟩]) ≠
      (Matrix.of fun j k : Fin 2 ↦
        overlapKernel 1 (ringMomentum 1 (![(0 : ℤ), 1] j))
          (![(⟨0, 0⟩ : WaveletMode 2), ⟨1, 0⟩] k)).det := by
  obtain ⟨_, hα₀, hne⟩ := twoParticle_overlap_ne_zero
  rw [bosonInner_eigenstateWave_waveletStateWave zero_lt_one (by decide) ![(0 : ℤ), 1] hα₀] at hne ⊢
  have hcnt : crossBoxPairCount (![(⟨0, 0⟩ : WaveletMode 2), ⟨1, 0⟩] : Fin 2 → WaveletMode 2) =
      1 := by
    rw [crossBoxPairCount_apply]
    let p₀ : {q : Fin 2 × Fin 2 // q.1 < q.2} := ⟨(0, 1), by decide⟩
    have huniv : (Finset.univ.filter fun p : {q : Fin 2 × Fin 2 // q.1 < q.2} ↦
        ((![(⟨0, 0⟩ : WaveletMode 2), ⟨1, 0⟩] : Fin 2 → WaveletMode 2) p.1.1).box ≠
          ((![(⟨0, 0⟩ : WaveletMode 2), ⟨1, 0⟩] : Fin 2 → WaveletMode 2) p.1.2).box) = {p₀} := by
      ext ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> simp [p₀] at hij ⊢
    rw [huniv, Finset.card_singleton]
  rw [hcnt, pow_one, neg_one_mul] at hne ⊢
  intro heq
  have hdet0 : (Matrix.of fun j k : Fin 2 ↦
      overlapKernel 1 (ringMomentum 1 (![(0 : ℤ), 1] j))
        (![(⟨0, 0⟩ : WaveletMode 2), ⟨1, 0⟩] k)).det = 0 := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    linear_combination -heq
  exact hne (by rw [hdet0, neg_zero])

end Papers.arxiv_2303_17494

end
