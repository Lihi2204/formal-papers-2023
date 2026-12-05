module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06124.EigenvectorStability

/-!
# Perturbed Gauge Capacitance Matrix Stability (Section 4, Remark 4.3)

This module formalizes Remark 4.3 in Section 4 (`\label{sect3}`,
`stabilityofskineffect2.tex:712-714`) of Ammari, Barandun, Davies, Hiltunen, and Liu
(`arXiv:2308.06124v1`):

- Defining the nonuniform gauge capacitance matrix `nonuniformGaugeCapMat` with spatially varying
  resonator spacings `sHat` and imaginary gauge potentials `γHat`, identifying its uniform case with
  `ODE.gaugeCapMat`, and establishing its exact right null-vector `1`.
- Decomposing `nonuniformGaugeCapMat` into `perturbedCornerToeplitz` via `gaugeLeftPert`,
  `gaugeRightPert`, and `gaugeDiagPert`, and proving an explicit `O(ε_0)` Lipschitz entry
  perturbation bound independent of `N`.
- Applying uniform small-disorder eigenvector stability (`exists_const_exponential_decay_all_modes`)
  to obtain `gauge_stability_under_spacing_and_gamma_pert`.

## Main declarations

- `Papers.arxiv_2308_06124.nonuniformGaugeCapMat`,
  `Papers.arxiv_2308_06124.nonuniformGaugeCapMat_uniform`,
  `Papers.arxiv_2308_06124.nonuniformGaugeCapMat_uniformChain`,
  `Papers.arxiv_2308_06124.nonuniformGaugeCapMat_mulVec_ones`: nonuniform gauge capacitance
  matrix, reduction to `ODE.gaugeCapMat`, and exact null-mode `1`.
- `Papers.arxiv_2308_06124.gaugeLeftPert`, `Papers.arxiv_2308_06124.gaugeRightPert`,
  `Papers.arxiv_2308_06124.gaugeDiagPert`,
  `Papers.arxiv_2308_06124.nonuniformGaugeCapMat_eq_perturbedCornerToeplitz`,
  `Papers.arxiv_2308_06124.nonuniformGaugeCapMat_perturbationLevel_le`: `O(ε_0)` reduction of
  spacing and gauge-potential perturbations to `perturbedCornerToeplitz`.
- `Papers.arxiv_2308_06124.gauge_stability_under_spacing_and_gamma_pert`: Remark 4.3
  (`stabilityofskineffect2.tex:712-714`), applying Theorem 4.1 to `nonuniformGaugeCapMat`.

## Source correspondence

- Remark 4.3 (`stabilityofskineffect2.tex:712-714`): `nonuniformGaugeCapMat`,
  `nonuniformGaugeCapMat_eq_perturbedCornerToeplitz`, `nonuniformGaugeCapMat_perturbationLevel_le`,
  `gauge_stability_under_spacing_and_gamma_pert`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2308_06124

/-! ### 1. Nonuniform Gauge Capacitance Matrix and `O(ε)` Entry Estimates -/

section NonuniformGaugeCap

/-- The `N × N` gauge capacitance matrix `\widehat{\mathcal{C}}^\gamma` for resonators of length
`ℓ`, local imaginary gauge potentials `γHat : Fin N → ℝ`, and inter-resonator spacings
`sHat : Fin (N - 1) → ℝ`. -/
noncomputable def nonuniformGaugeCapMat (N : ℕ) (ℓ : ℝ)
    (γHat : Fin N → ℝ) (sHat : Fin (N - 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (if hi0 : 0 < i.1 then
        -((γHat i / sHat ⟨i.1 - 1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ))))
      else 0) +
      (if hiN : i.1 + 1 < N then
        (γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ)))
      else 0)
    else if h1 : i.1 = j.1 + 1 then
      (γHat i / sHat ⟨j.1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ)))
    else if h2 : i.1 + 1 = j.1 then
      -((γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ))))
    else 0

/-- Unfolding lemma for `nonuniformGaugeCapMat`. -/
theorem nonuniformGaugeCapMat_def (N : ℕ) (ℓ : ℝ) (γHat : Fin N → ℝ) (sHat : Fin (N - 1) → ℝ) :
    nonuniformGaugeCapMat N ℓ γHat sHat = Matrix.of fun i j ↦
      if i = j then
        (if hi0 : 0 < i.1 then
          -((γHat i / sHat ⟨i.1 - 1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ))))
        else 0) +
        (if hiN : i.1 + 1 < N then
          (γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ)))
        else 0)
      else if h1 : i.1 = j.1 + 1 then
        (γHat i / sHat ⟨j.1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ)))
      else if h2 : i.1 + 1 = j.1 then
        -((γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ))))
      else 0 := by rfl

/-- Entry evaluation for `nonuniformGaugeCapMat`. -/
@[simp]
theorem nonuniformGaugeCapMat_apply (N : ℕ) (ℓ : ℝ) (γHat : Fin N → ℝ) (sHat : Fin (N - 1) → ℝ)
    (i j : Fin N) :
    nonuniformGaugeCapMat N ℓ γHat sHat i j =
      if i = j then
        (if hi0 : 0 < i.1 then
          -((γHat i / sHat ⟨i.1 - 1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ))))
        else 0) +
        (if hiN : i.1 + 1 < N then
          (γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ)))
        else 0)
      else if h1 : i.1 = j.1 + 1 then
        (γHat i / sHat ⟨j.1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ)))
      else if h2 : i.1 + 1 = j.1 then
        -((γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ))))
      else 0 := by rfl

/-- For uniform potential `γ` and spacing `s`, `nonuniformGaugeCapMat` coincides with
`ODE.gaugeCapMat N γ ℓ s` when `2 ≤ N`, `γ ≠ 0`, and `ℓ ≠ 0`. -/
theorem nonuniformGaugeCapMat_uniform {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ} (hγ : γ ≠ 0)
    (hℓ : ℓ ≠ 0) :
    nonuniformGaugeCapMat N ℓ (fun _ ↦ γ) (fun _ ↦ s) = ODE.gaugeCapMat N γ ℓ s := by
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ hℓ
  dsimp only at hsum
  ext i j
  rw [nonuniformGaugeCapMat_apply, ODE.gaugeCapMat_apply hN hγ hℓ]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    split_ifs
    all_goals first | omega | linarith
  · simp only [hij, ↓reduceIte]
    split_ifs
    all_goals first | omega | ring

/-- Uniform-chain specialization using `ODE.SubwavelengthChain.uniform`. -/
theorem nonuniformGaugeCapMat_uniformChain {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ} (hγ : γ ≠ 0)
    (hℓ : 0 < ℓ) (hs : 0 < s) :
    nonuniformGaugeCapMat N ℓ (fun _ ↦ γ) (ODE.SubwavelengthChain.uniform N ℓ s hℓ hs).spacing =
      ODE.gaugeCapMat N γ ℓ s := by
  have hsp : (ODE.SubwavelengthChain.uniform N ℓ s hℓ hs).spacing = fun _ ↦ s := by
    ext j; exact ODE.SubwavelengthChain.uniform_spacing N ℓ s hℓ hs j
  rw [hsp]
  exact nonuniformGaugeCapMat_uniform hN hγ (ne_of_gt hℓ)

/-- The constant all-ones vector lies in the right nullspace of `nonuniformGaugeCapMat`. -/
theorem nonuniformGaugeCapMat_mulVec_ones (N : ℕ) (ℓ : ℝ) (γHat : Fin N → ℝ)
    (sHat : Fin (N - 1) → ℝ) :
    nonuniformGaugeCapMat N ℓ γHat sHat *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  have hzero : ∀ j : Fin N, i ≠ j → i.1 ≠ j.1 + 1 → i.1 + 1 ≠ j.1 →
      nonuniformGaugeCapMat N ℓ γHat sHat i j = 0 := fun j hij h1 h2 ↦ by
    rw [nonuniformGaugeCapMat_apply]
    simp [hij, h1, h2]
  by_cases hi0 : i.1 = 0
  · by_cases hiN : i.1 + 1 < N
    · let i1 : Fin N := ⟨1, by omega⟩
      have hne : i1 ≠ i := Fin.ne_of_val_ne (by dsimp [i1]; omega)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Finset.sum_eq_single_of_mem i1 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
      · have hdiag : nonuniformGaugeCapMat N ℓ γHat sHat i i =
            (γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ))) := by
          rw [nonuniformGaugeCapMat_apply]
          simp only [↓reduceIte]
          split_ifs
          all_goals first | omega | ring
        have hsup : nonuniformGaugeCapMat N ℓ γHat sHat i i1 =
            -((γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ)))) := by
          rw [nonuniformGaugeCapMat_apply]
          have h01 : i ≠ i1 := hne.symm
          have h11 : i.1 ≠ i1.1 + 1 := by dsimp [i1]; omega
          have h12 : i.1 + 1 = i1.1 := by dsimp [i1]; omega
          simp [h01, h11, h12]
        rw [hdiag, hsup, add_neg_cancel]
      · intro j hjmem hjne
        exact hzero j (Ne.symm (Finset.mem_erase.mp hjmem).1) (by omega)
          (fun h ↦ hjne (Fin.ext (by dsimp [i1]; omega)))
    · have hN1 : N = 1 := by omega
      subst hN1
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [nonuniformGaugeCapMat_apply]
        simp
      · intro j _ hj; exact absurd (Subsingleton.elim j i) hj
  · have h0gt : 0 < i.1 := Nat.pos_of_ne_zero hi0
    by_cases hiN : i.1 + 1 < N
    · let ip : Fin N := ⟨i.1 - 1, by omega⟩
      let isuc : Fin N := ⟨i.1 + 1, hiN⟩
      have hip_lt : ip.1 < N - 1 := by dsimp [ip]; omega
      have hne1 : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
      have hne2 : isuc ≠ i := Fin.ne_of_val_ne (by dsimp [isuc]; omega)
      have hne3 : isuc ≠ ip := Fin.ne_of_val_ne (by dsimp [ip, isuc]; omega)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩),
        Finset.sum_eq_single_of_mem isuc (Finset.mem_erase.mpr
          ⟨hne3, Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ _⟩⟩)]
      · have hdiag : nonuniformGaugeCapMat N ℓ γHat sHat i i =
            -((γHat i / sHat ⟨i.1 - 1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ)))) +
              (γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ))) := by
          rw [nonuniformGaugeCapMat_apply]
          simp [h0gt, hiN]
        have hsub : nonuniformGaugeCapMat N ℓ γHat sHat i ip =
            (γHat i / sHat ⟨ip.1, hip_lt⟩) * (1 / (1 - Real.exp (γHat i * ℓ))) := by
          rw [nonuniformGaugeCapMat_apply]
          have hp1 : i.1 = ip.1 + 1 := by dsimp [ip]; omega
          simp [hne1.symm, hp1]
        have hsup : nonuniformGaugeCapMat N ℓ γHat sHat i isuc =
            -((γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ)))) := by
          rw [nonuniformGaugeCapMat_apply]
          have hs1 : i.1 ≠ isuc.1 + 1 := by dsimp [isuc]; omega
          have hs2 : i.1 + 1 = isuc.1 := by dsimp [isuc]
          simp [hne2.symm, hs1, hs2]
        have hip_eq : (⟨ip.1, hip_lt⟩ : Fin (N - 1)) = ⟨i.1 - 1, by omega⟩ := Fin.ext rfl
        rw [hdiag, hsub, hsup, hip_eq]
        ring
      · intro j hjmem hjne
        exact hzero j (Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hjmem).2).1)
          (fun h ↦ (Finset.mem_erase.mp hjmem).1 (Fin.ext (by dsimp [ip]; omega)))
          (fun h ↦ hjne (Fin.ext (by dsimp [isuc]; omega)))
    · let ip : Fin N := ⟨i.1 - 1, by omega⟩
      have hip_lt : ip.1 < N - 1 := by dsimp [ip]; omega
      have hne : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Finset.sum_eq_single_of_mem ip (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
      · have hdiag : nonuniformGaugeCapMat N ℓ γHat sHat i i =
            -((γHat i / sHat ⟨i.1 - 1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ)))) := by
          rw [nonuniformGaugeCapMat_apply]
          simp [h0gt, hiN]
        have hsub : nonuniformGaugeCapMat N ℓ γHat sHat i ip =
            (γHat i / sHat ⟨ip.1, hip_lt⟩) * (1 / (1 - Real.exp (γHat i * ℓ))) := by
          rw [nonuniformGaugeCapMat_apply]
          have hp1 : i.1 = ip.1 + 1 := by dsimp [ip]; omega
          simp [hne.symm, hp1]
        have hip_eq : (⟨ip.1, hip_lt⟩ : Fin (N - 1)) = ⟨i.1 - 1, by omega⟩ := Fin.ext rfl
        rw [hdiag, hsub, hip_eq]
        ring
      · intro j hjmem hjne
        exact hzero j (Ne.symm (Finset.mem_erase.mp hjmem).1)
          (fun h ↦ hjne (Fin.ext (by dsimp [ip]; omega))) (by omega)

/-- Subdiagonal entry perturbation `ε_{η, i}` induced by `γHat` and `sHat`. -/
noncomputable def gaugeLeftPert (N : ℕ) (γ ℓ s : ℝ) (γHat : Fin N → ℝ)
    (sHat : Fin (N - 1) → ℝ) : Fin N → ℝ :=
  fun i ↦
    if hi : 0 < i.1 then
      (γHat i / sHat ⟨i.1 - 1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ))) -
        (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    else 0

/-- Unfolding lemma for `gaugeLeftPert`. -/
theorem gaugeLeftPert_def (N : ℕ) (γ ℓ s : ℝ) (γHat : Fin N → ℝ)
    (sHat : Fin (N - 1) → ℝ) (i : Fin N) :
    gaugeLeftPert N γ ℓ s γHat sHat i =
      if hi : 0 < i.1 then
        (γHat i / sHat ⟨i.1 - 1, by omega⟩) * (1 / (1 - Real.exp (γHat i * ℓ))) -
          (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
      else 0 := by rfl

/-- Superdiagonal entry perturbation `ε_{β, i}` induced by `γHat` and `sHat`. -/
noncomputable def gaugeRightPert (N : ℕ) (γ ℓ s : ℝ) (γHat : Fin N → ℝ)
    (sHat : Fin (N - 1) → ℝ) : Fin N → ℝ :=
  fun i ↦
    if hi : i.1 + 1 < N then
      -((γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ)))) -
        (-(γ / s) * (1 / (1 - Real.exp (-γ * ℓ))))
    else 0

/-- Unfolding lemma for `gaugeRightPert`. -/
theorem gaugeRightPert_def (N : ℕ) (γ ℓ s : ℝ) (γHat : Fin N → ℝ)
    (sHat : Fin (N - 1) → ℝ) (i : Fin N) :
    gaugeRightPert N γ ℓ s γHat sHat i =
      if hi : i.1 + 1 < N then
        -((γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ)))) -
          (-(γ / s) * (1 / (1 - Real.exp (-γ * ℓ))))
      else 0 := by rfl

/-- Diagonal entry perturbation `ε_{α, i} = -ε_{η, i} - ε_{β, i}` induced by `γHat` and
`sHat`. -/
noncomputable def gaugeDiagPert (N : ℕ) (γ ℓ s : ℝ) (γHat : Fin N → ℝ)
    (sHat : Fin (N - 1) → ℝ) : Fin N → ℝ :=
  fun i ↦ -gaugeLeftPert N γ ℓ s γHat sHat i - gaugeRightPert N γ ℓ s γHat sHat i

/-- Unfolding lemma for `gaugeDiagPert`. -/
theorem gaugeDiagPert_def (N : ℕ) (γ ℓ s : ℝ) (γHat : Fin N → ℝ)
    (sHat : Fin (N - 1) → ℝ) (i : Fin N) :
    gaugeDiagPert N γ ℓ s γHat sHat i =
      -gaugeLeftPert N γ ℓ s γHat sHat i - gaugeRightPert N γ ℓ s γHat sHat i := by rfl

/-- Exact identification of `nonuniformGaugeCapMat N ℓ γHat sHat` with
`perturbedCornerToeplitz N η α β η β (gaugeLeftPert ...) (gaugeDiagPert ...) (gaugeRightPert ...)`
for `2 ≤ N`, `γ ≠ 0`, and `ℓ ≠ 0`. -/
theorem nonuniformGaugeCapMat_eq_perturbedCornerToeplitz {N : ℕ} (hN : 2 ≤ N)
    {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) (γHat : Fin N → ℝ) (sHat : Fin (N - 1) → ℝ) :
    let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
    let α := (γ / s) * Real.coth (γ * ℓ / 2)
    let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
    nonuniformGaugeCapMat N ℓ γHat sHat =
      perturbedCornerToeplitz N η α β η β
        (gaugeLeftPert N γ ℓ s γHat sHat)
        (gaugeDiagPert N γ ℓ s γHat sHat)
        (gaugeRightPert N γ ℓ s γHat sHat) := by
  dsimp only
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ hℓ
  dsimp only at hsum
  ext i j
  rw [nonuniformGaugeCapMat_apply, perturbedCornerToeplitz_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, gaugeDiagPert_def, gaugeLeftPert_def, gaugeRightPert_def]
    split_ifs
    all_goals first | omega | linarith
  · simp only [hij, ↓reduceIte]
    by_cases h1 : i.1 = j.1 + 1
    · have hip_eq : (⟨j.1, by omega⟩ : Fin (N - 1)) = ⟨i.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [gaugeLeftPert_def]
      split_ifs
      all_goals first | omega | (rw [hip_eq]; ring)
    · by_cases h2 : i.1 + 1 = j.1
      · rw [gaugeRightPert_def]
        split_ifs
        all_goals first | omega | ring
      · simp [h1, h2]

private noncomputable def gaugeEntryFn (ℓ g x : ℝ) : ℝ :=
  (g / x) * (1 / (1 - Real.exp (g * ℓ)))

private lemma abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ Real.exp (max u v) * |u - v| := by
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    have hexp_pos : 0 < Real.exp v := Real.exp_pos v
    have hadd := Real.add_one_le_exp (u - v)
    have h1 : 1 - Real.exp (u - v) ≤ v - u := by linarith
    have hfac : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have hle : Real.exp v * (1 - Real.exp (u - v)) ≤ Real.exp v * (v - u) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
    have hmax : Real.exp v ≤ Real.exp (max u v) := Real.exp_le_exp.mpr (le_max_right u v)
    calc Real.exp v - Real.exp u
        = Real.exp v * (1 - Real.exp (u - v)) := hfac
      _ ≤ Real.exp v * (v - u) := hle
      _ ≤ Real.exp (max u v) * (v - u) := mul_le_mul_of_nonneg_right hmax (sub_nonneg.mpr huv)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hadd := Real.add_one_le_exp (v - u)
    have h1 : 1 - Real.exp (v - u) ≤ u - v := by linarith
    have hfac : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (v - u)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have hle : Real.exp u * (1 - Real.exp (v - u)) ≤ Real.exp u * (u - v) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
    have hmax : Real.exp u ≤ Real.exp (max u v) := Real.exp_le_exp.mpr (le_max_left u v)
    calc Real.exp u - Real.exp v
        = Real.exp u * (1 - Real.exp (v - u)) := hfac
      _ ≤ Real.exp u * (u - v) := hle
      _ ≤ Real.exp (max u v) * (u - v) := mul_le_mul_of_nonneg_right hmax (sub_nonneg.mpr hvu)

private lemma abs_one_sub_exp_ge_of_ge {t m : ℝ} (hm : 0 < m) (ht : m ≤ |t|) :
    m / (1 + m) ≤ |1 - Real.exp t| := by
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    have hadd := Real.add_one_le_exp t
    have hge : m ≤ Real.exp t - 1 := by linarith
    have hsub : |1 - Real.exp t| = Real.exp t - 1 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hsub]
    have hm1 : m / (1 + m) ≤ m :=
      div_le_self (le_of_lt hm) (by linarith)
    exact le_trans hm1 hge
  · rw [abs_of_neg ht0] at ht
    have hadd := Real.add_one_le_exp (-t)
    have hpos_t : 0 < 1 - t := by linarith
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hinv : Real.exp t ≤ 1 / (1 - t) := by
      have heq : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [heq, one_div]
      exact inv_anti₀ hpos_t (by linarith : 1 - t ≤ Real.exp (-t))
    have h1 : 1 - 1 / (1 - t) ≤ 1 - Real.exp t := by linarith
    have hpos_t' : 1 + (-t) ≠ 0 := by linarith
    have hfrac : 1 - 1 / (1 - t) = (-t) / (1 + (-t)) := by
      field_simp [ne_of_gt hpos_t, hpos_t']; ring
    have hmono : m / (1 + m) ≤ (-t) / (1 + (-t)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hge : m / (1 + m) ≤ 1 - Real.exp t := by linarith
    have hpos_diff : 0 ≤ 1 - Real.exp t := by
      have : 0 < m / (1 + m) := div_pos hm (by linarith)
      linarith
    rwa [abs_of_nonneg hpos_diff]

private lemma abs_gaugeEntryFn_sub_le {ℓ g₀ x₀ g x ε₀ : ℝ}
    (hℓ : 0 < ℓ) (hg₀ : g₀ ≠ 0) (hx₀ : 0 < x₀) (hε₀ : 0 ≤ ε₀)
    (hbound : ε₀ ≤ min (|g₀| / 2) (x₀ / 2))
    (hg : |g - g₀| ≤ ε₀) (hx : |x - x₀| ≤ ε₀) :
    let m := |g₀| * ℓ / 2
    let d := m / (1 + m)
    let Cnum := (x₀ + |g₀|) * (1 + Real.exp (|g₀| * ℓ)) +
      (3 / 2) * |g₀| * x₀ * ℓ * Real.exp ((3 / 2) * |g₀| * ℓ)
    |gaugeEntryFn ℓ g x - gaugeEntryFn ℓ g₀ x₀| ≤
      (Cnum / ((x₀ / 2) * x₀ * d ^ 2)) * ε₀ := by
  dsimp only
  set m := |g₀| * ℓ / 2
  set d := m / (1 + m)
  set Cnum := (x₀ + |g₀|) * (1 + Real.exp (|g₀| * ℓ)) +
    (3 / 2) * |g₀| * x₀ * ℓ * Real.exp ((3 / 2) * |g₀| * ℓ)
  have hg₀_pos : 0 < |g₀| := abs_pos.mpr hg₀
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hε_g : ε₀ ≤ |g₀| / 2 := le_trans hbound (min_le_left _ _)
  have hε_x : ε₀ ≤ x₀ / 2 := le_trans hbound (min_le_right _ _)
  have hg_abs_lb : |g₀| / 2 ≤ |g| := by
    have h := abs_sub_abs_le_abs_sub g₀ g
    rw [abs_sub_comm] at h
    linarith
  have hg_abs_ub : |g| ≤ (3 / 2) * |g₀| := by
    have h := abs_sub_abs_le_abs_sub g g₀
    linarith
  have hx_lb : x₀ / 2 ≤ x := by linarith [(abs_le.mp hx).1]
  have hx_ub : x ≤ (3 / 2) * x₀ := by linarith [(abs_le.mp hx).2]
  have hx_pos : 0 < x := by linarith
  have h1g : d ≤ |1 - Real.exp (g * ℓ)| := by
    refine abs_one_sub_exp_ge_of_ge hm_pos ?_
    rw [abs_mul, abs_of_pos hℓ]
    dsimp [m]
    nlinarith
  have h1g₀ : d ≤ |1 - Real.exp (g₀ * ℓ)| := by
    refine abs_one_sub_exp_ge_of_ge hm_pos ?_
    rw [abs_mul, abs_of_pos hℓ]
    dsimp [m]
    nlinarith
  have hden_g_ne : 1 - Real.exp (g * ℓ) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h1g; linarith
  have hden_g₀_ne : 1 - Real.exp (g₀ * ℓ) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h1g₀; linarith
  have hdiff_eq : gaugeEntryFn ℓ g x - gaugeEntryFn ℓ g₀ x₀ =
      ((g - g₀) * x₀ * (1 - Real.exp (g₀ * ℓ)) + g₀ * (x₀ - x) * (1 - Real.exp (g₀ * ℓ)) +
        g₀ * x * (Real.exp (g * ℓ) - Real.exp (g₀ * ℓ))) /
      (x * (1 - Real.exp (g * ℓ)) * (x₀ * (1 - Real.exp (g₀ * ℓ)))) := by
    dsimp [gaugeEntryFn]
    simp only [div_mul_div_comm, mul_one]
    rw [div_sub_div _ _ (mul_ne_zero (ne_of_gt hx_pos) hden_g_ne)
      (mul_ne_zero (ne_of_gt hx₀) hden_g₀_ne)]
    congr 1
    ring
  have hexp0_ub : |1 - Real.exp (g₀ * ℓ)| ≤ 1 + Real.exp (|g₀| * ℓ) := by
    calc |1 - Real.exp (g₀ * ℓ)|
        ≤ |1| + |Real.exp (g₀ * ℓ)| := abs_sub _ _
      _ = 1 + Real.exp (g₀ * ℓ) := by rw [abs_one, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 + Real.exp (|g₀| * ℓ) := by gcongr; exact le_abs_self _
  have hexp_diff : |Real.exp (g * ℓ) - Real.exp (g₀ * ℓ)| ≤
      Real.exp ((3 / 2) * |g₀| * ℓ) * (ℓ * ε₀) := by
    have hle := abs_exp_sub_exp_le (g * ℓ) (g₀ * ℓ)
    have hmax : max (g * ℓ) (g₀ * ℓ) ≤ (3 / 2) * |g₀| * ℓ := by
      refine max_le ?_ ?_
      · calc g * ℓ ≤ |g| * ℓ := mul_le_mul_of_nonneg_right (le_abs_self g) (le_of_lt hℓ)
          _ ≤ (3 / 2) * |g₀| * ℓ := by gcongr
      · calc g₀ * ℓ ≤ |g₀| * ℓ := mul_le_mul_of_nonneg_right (le_abs_self g₀) (le_of_lt hℓ)
          _ ≤ (3 / 2) * |g₀| * ℓ := by nlinarith [mul_pos hg₀_pos hℓ]
    have hdiff_gl : |g * ℓ - g₀ * ℓ| ≤ ℓ * ε₀ := by
      rw [← sub_mul, abs_mul, abs_of_pos hℓ]
      nlinarith
    calc |Real.exp (g * ℓ) - Real.exp (g₀ * ℓ)|
        ≤ Real.exp (max (g * ℓ) (g₀ * ℓ)) * |g * ℓ - g₀ * ℓ| := hle
      _ ≤ Real.exp ((3 / 2) * |g₀| * ℓ) * (ℓ * ε₀) :=
          mul_le_mul (Real.exp_le_exp.mpr hmax) hdiff_gl (abs_nonneg _)
            (le_of_lt (Real.exp_pos _))
  have hnum_ub :
      |(g - g₀) * x₀ * (1 - Real.exp (g₀ * ℓ)) + g₀ * (x₀ - x) * (1 - Real.exp (g₀ * ℓ)) +
        g₀ * x * (Real.exp (g * ℓ) - Real.exp (g₀ * ℓ))| ≤ Cnum * ε₀ := by
    have h1 : |(g - g₀) * x₀ * (1 - Real.exp (g₀ * ℓ))| ≤
        ε₀ * x₀ * (1 + Real.exp (|g₀| * ℓ)) := by
      rw [abs_mul, abs_mul, abs_of_pos hx₀]
      gcongr
    have h2 : |g₀ * (x₀ - x) * (1 - Real.exp (g₀ * ℓ))| ≤
        |g₀| * ε₀ * (1 + Real.exp (|g₀| * ℓ)) := by
      rw [abs_mul, abs_mul, abs_sub_comm x₀ x]
      gcongr
    have h3 : |g₀ * x * (Real.exp (g * ℓ) - Real.exp (g₀ * ℓ))| ≤
        |g₀| * ((3 / 2) * x₀) * (Real.exp ((3 / 2) * |g₀| * ℓ) * (ℓ * ε₀)) := by
      rw [abs_mul, abs_mul, abs_of_pos hx_pos]
      gcongr
    have htri : |(g - g₀) * x₀ * (1 - Real.exp (g₀ * ℓ)) +
          g₀ * (x₀ - x) * (1 - Real.exp (g₀ * ℓ)) +
          g₀ * x * (Real.exp (g * ℓ) - Real.exp (g₀ * ℓ))| ≤
        |(g - g₀) * x₀ * (1 - Real.exp (g₀ * ℓ))| +
          |g₀ * (x₀ - x) * (1 - Real.exp (g₀ * ℓ))| +
          |g₀ * x * (Real.exp (g * ℓ) - Real.exp (g₀ * ℓ))| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    calc |(g - g₀) * x₀ * (1 - Real.exp (g₀ * ℓ)) + g₀ * (x₀ - x) * (1 - Real.exp (g₀ * ℓ)) +
            g₀ * x * (Real.exp (g * ℓ) - Real.exp (g₀ * ℓ))|
        ≤ ε₀ * x₀ * (1 + Real.exp (|g₀| * ℓ)) + |g₀| * ε₀ * (1 + Real.exp (|g₀| * ℓ)) +
            |g₀| * ((3 / 2) * x₀) * (Real.exp ((3 / 2) * |g₀| * ℓ) * (ℓ * ε₀)) := by linarith
      _ = Cnum * ε₀ := by dsimp [Cnum]; ring
  have hden_lb : (x₀ / 2) * x₀ * d ^ 2 ≤
      |x * (1 - Real.exp (g * ℓ)) * (x₀ * (1 - Real.exp (g₀ * ℓ)))| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_pos hx₀]
    calc (x₀ / 2) * x₀ * d ^ 2
        = (x₀ / 2) * d * (x₀ * d) := by ring
      _ ≤ x * |1 - Real.exp (g * ℓ)| * (x₀ * |1 - Real.exp (g₀ * ℓ)|) := by
          gcongr
  have hden_pos : 0 < (x₀ / 2) * x₀ * d ^ 2 := by positivity
  rw [hdiff_eq, abs_div]
  calc |((g - g₀) * x₀ * (1 - Real.exp (g₀ * ℓ)) + g₀ * (x₀ - x) * (1 - Real.exp (g₀ * ℓ)) +
          g₀ * x * (Real.exp (g * ℓ) - Real.exp (g₀ * ℓ)))| /
          |x * (1 - Real.exp (g * ℓ)) * (x₀ * (1 - Real.exp (g₀ * ℓ)))|
      ≤ (Cnum * ε₀) / |x * (1 - Real.exp (g * ℓ)) * (x₀ * (1 - Real.exp (g₀ * ℓ)))| :=
          div_le_div_of_nonneg_right hnum_ub (abs_nonneg _)
    _ ≤ (Cnum * ε₀) / ((x₀ / 2) * x₀ * d ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) hε₀) hden_pos hden_lb
    _ = (Cnum / ((x₀ / 2) * x₀ * d ^ 2)) * ε₀ := by ring

/-- Uniform `O(ε_0)` entry perturbation bound (`stabilityofskineffect2.tex:712-714`): for fixed
`γ ≠ 0`, `ℓ > 0`, `s > 0`, there exist `δ_0 > 0` and `L ≥ 0` (independent of `N`, `γHat`, `sHat`)
such that whenever `0 ≤ ε_0 ≤ δ_0`, `|γHat i - γ| ≤ ε_0`, and `|sHat j - s| ≤ ε_0`,
`nonuniformGaugeCapMat N ℓ γHat sHat` differs from `ODE.gaugeCapMat N γ ℓ s` by tridiagonal
perturbations of amplitude `perturbationLevel ≤ L * ε_0`. -/
theorem nonuniformGaugeCapMat_perturbationLevel_le {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : 0 < ℓ)
    (hs : 0 < s) :
    ∃ (δ₀ L : ℝ), 0 < δ₀ ∧ 0 ≤ L ∧
      ∀ (N : ℕ) [NeZero N], 2 ≤ N →
        ∀ (γHat : Fin N → ℝ) (sHat : Fin (N - 1) → ℝ) {ε₀ : ℝ},
          0 ≤ ε₀ → ε₀ ≤ δ₀ →
          (∀ i : Fin N, |γHat i - γ| ≤ ε₀) →
          (∀ j : Fin (N - 1), |sHat j - s| ≤ ε₀) →
          perturbationLevel
            (gaugeLeftPert N γ ℓ s γHat sHat)
            (gaugeDiagPert N γ ℓ s γHat sHat)
            (gaugeRightPert N γ ℓ s γHat sHat) ≤ L * ε₀ := by
  let δ₀ : ℝ := min (|γ| / 2) (s / 2)
  let m := |γ| * ℓ / 2
  let d := m / (1 + m)
  let Cnum := (s + |γ|) * (1 + Real.exp (|γ| * ℓ)) +
    (3 / 2) * |γ| * s * ℓ * Real.exp ((3 / 2) * |γ| * ℓ)
  let L₀ := Cnum / ((s / 2) * s * d ^ 2)
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hL₀_nn : 0 ≤ L₀ := by dsimp [L₀, Cnum, d, m]; positivity
  refine ⟨δ₀, 2 * L₀, hδ₀_pos, by positivity,
    fun N _ hN γHat sHat ε₀ hε₀_nn hε₀_le hγ_bd hs_bd ↦ ?_⟩
  rw [perturbationLevel_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hL_bound : |gaugeLeftPert N γ ℓ s γHat sHat i| ≤ L₀ * ε₀ := by
    rw [gaugeLeftPert_def]
    split_ifs with hi
    · have hb := abs_gaugeEntryFn_sub_le hℓ hγ hs hε₀_nn hε₀_le (hγ_bd i)
        (hs_bd ⟨i.1 - 1, by omega⟩)
      simpa [gaugeEntryFn, L₀, Cnum, d, m] using hb
    · rw [abs_zero]; exact mul_nonneg hL₀_nn hε₀_nn
  have hR_bound : |gaugeRightPert N γ ℓ s γHat sHat i| ≤ L₀ * ε₀ := by
    rw [gaugeRightPert_def]
    split_ifs with hi
    · have hneg_γ : -γ ≠ 0 := neg_ne_zero.mpr hγ
      have hneg_diff : |-γHat i - -γ| ≤ ε₀ := by
        rw [show -γHat i - -γ = -(γHat i - γ) by ring, abs_neg]
        exact hγ_bd i
      have hneg_le : ε₀ ≤ min (|-γ| / 2) (s / 2) := by rwa [abs_neg]
      have hb := abs_gaugeEntryFn_sub_le hℓ hneg_γ hs hε₀_nn hneg_le hneg_diff
        (hs_bd ⟨i.1, by omega⟩)
      have heq_f : gaugeEntryFn ℓ (-γHat i) (sHat ⟨i.1, by omega⟩) - gaugeEntryFn ℓ (-γ) s =
          -((γHat i / sHat ⟨i.1, by omega⟩) * (1 / (1 - Real.exp (-γHat i * ℓ)))) -
            (-(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))) := by
        dsimp [gaugeEntryFn]; ring
      rw [heq_f] at hb
      simpa [abs_neg, L₀, Cnum, d, m] using hb
    · rw [abs_zero]; exact mul_nonneg hL₀_nn hε₀_nn
  have hD_bound : |gaugeDiagPert N γ ℓ s γHat sHat i| ≤ 2 * L₀ * ε₀ := by
    rw [gaugeDiagPert_def]
    calc |-gaugeLeftPert N γ ℓ s γHat sHat i - gaugeRightPert N γ ℓ s γHat sHat i|
        ≤ |-gaugeLeftPert N γ ℓ s γHat sHat i| + |gaugeRightPert N γ ℓ s γHat sHat i| :=
          abs_sub _ _
      _ = |gaugeLeftPert N γ ℓ s γHat sHat i| + |gaugeRightPert N γ ℓ s γHat sHat i| := by
          rw [abs_neg]
      _ ≤ L₀ * ε₀ + L₀ * ε₀ := add_le_add hL_bound hR_bound
      _ = 2 * L₀ * ε₀ := by ring
  refine max_le (le_trans hL_bound (by nlinarith))
    (max_le hD_bound (le_trans hR_bound (by nlinarith)))

/-- Perturbed-chain eigenvector stability (`stabilityofskineffect2.tex:712-714`): when
`0 < γ, ℓ, s` satisfy the uniform skin-effect regime `exp (-γ * ℓ / 2) < √2 - 1`, there exists a
constant `c₀ > 0` such that for any `N ≥ 2` and perturbations of the spacings `{s_i}` and gauge
coefficients `{γ_i}` of strength `ε_0 < c_0 / N^2`, all `N - 1` nontrivial eigenvectors of
`nonuniformGaugeCapMat` exhibit exponential decay with eigenvalues matching `gaugeEig N γ ℓ s`. -/
theorem gauge_stability_under_spacing_and_gamma_pert {γ ℓ s : ℝ}
    (hγ : 0 < γ) (hℓ : 0 < ℓ) (hs : 0 < s)
    (hskin : Real.exp (-γ * ℓ / 2) < Real.sqrt 2 - 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (N : ℕ) [NeZero N], 2 ≤ N →
        ∀ (γHat : Fin N → ℝ) (sHat : Fin (N - 1) → ℝ) {ε₀ : ℝ},
          0 ≤ ε₀ → ε₀ < c₀ / (N : ℝ) ^ 2 →
          (∀ i : Fin N, |γHat i - γ| ≤ ε₀) →
          (∀ j : Fin (N - 1), |sHat j - s| ≤ ε₀) →
          let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
          let α := (γ / s) * Real.coth (γ * ℓ / 2)
          let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
          let εη := gaugeLeftPert N γ ℓ s γHat sHat
          let εα := gaugeDiagPert N γ ℓ s γHat sHat
          let εβ := gaugeRightPert N γ ℓ s γHat sHat
          let ε := perturbationLevel εη εα εβ
          let hT := isHermitian_perturbedSymTridiagCorner N η α β η β εη εα εβ
          ∃ π : Equiv.Perm (Fin N), ∀ k : Fin N, k.1 ≠ 0 →
            let lamHat := hT.eigenvalues₀ (Fin.cast (@Fintype.card_fin N).symm (π k))
            ∃ (xHat : Fin N → ℝ) (q C : ℝ),
              xHat ≠ 0 ∧
              nonuniformGaugeCapMat N ℓ γHat sHat *ᵥ xHat = lamHat • xHat ∧
              |lamHat - gaugeEig N γ ℓ s k| ≤ eigvecStabConstTwo η β ε * ε ∧
              (0 < q ∧ q < 1) ∧ 0 ≤ C ∧
              ∀ j : Fin N, |xHat j| ≤ C * q ^ j.1 := by
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hℓ0 : ℓ ≠ 0 := ne_of_gt hℓ
  have hs0 : s ≠ 0 := ne_of_gt hs
  set η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
  set α := (γ / s) * Real.coth (γ * ℓ / 2)
  set β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ0 hℓ0
  have hpos_ratio := gaugeCapMat_params_pos_and_ratio hγ0 hℓ0 hs0
  dsimp only at hsum hpos_ratio
  have hηβ : 0 < η * β := hpos_ratio.1
  have hratio : η / β = Real.exp (-γ * ℓ) := hpos_ratio.2
  have hs_eq : Real.sqrt (η / β) = Real.exp (-γ * ℓ / 2) := by
    rw [hratio, ← Real.exp_half]
  have hs_lt : Real.sqrt (η / β) < Real.sqrt 2 - 1 := by rwa [hs_eq]
  obtain ⟨c, hc_pos, hstab⟩ := exists_const_exponential_decay_all_modes hηβ hs_lt
  obtain ⟨δ₀, L, hδ₀_pos, hL_nn, hbound⟩ :=
    nonuniformGaugeCapMat_perturbationLevel_le hγ0 hℓ hs
  let c₀ : ℝ := min δ₀ (c / (L + 1))
  have hc₀_pos : 0 < c₀ := lt_min hδ₀_pos (div_pos hc_pos (by linarith))
  refine ⟨c₀, hc₀_pos, fun N _ hN γHat sHat ε₀ hε₀_nn hε₀_lt hγ_bd hs_bd ↦ ?_⟩
  dsimp only
  have hN_sq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hε₀_lt_c₀ : ε₀ < c₀ :=
    lt_of_lt_of_le hε₀_lt (div_le_self (le_of_lt hc₀_pos) hN_sq)
  have hε₀_le_δ₀ : ε₀ ≤ δ₀ := le_trans (le_of_lt hε₀_lt_c₀) (min_le_left _ _)
  have hε_le_L : perturbationLevel
      (gaugeLeftPert N γ ℓ s γHat sHat)
      (gaugeDiagPert N γ ℓ s γHat sHat)
      (gaugeRightPert N γ ℓ s γHat sHat) ≤ L * ε₀ :=
    hbound N hN γHat sHat hε₀_nn hε₀_le_δ₀ hγ_bd hs_bd
  have hc₀_le : c₀ ≤ c / (L + 1) := min_le_right _ _
  have hε_lt_cN : perturbationLevel
      (gaugeLeftPert N γ ℓ s γHat sHat)
      (gaugeDiagPert N γ ℓ s γHat sHat)
      (gaugeRightPert N γ ℓ s γHat sHat) < c / (N : ℝ) ^ 2 := by
    have h1 : L * ε₀ < L * (c₀ / (N : ℝ) ^ 2) + (c₀ / (N : ℝ) ^ 2) := by
      have hc0N : 0 < c₀ / (N : ℝ) ^ 2 := by positivity
      calc L * ε₀ ≤ L * (c₀ / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (le_of_lt hε₀_lt) hL_nn
        _ < L * (c₀ / (N : ℝ) ^ 2) + c₀ / (N : ℝ) ^ 2 := lt_add_of_pos_right _ hc0N
    have h2 : L * (c₀ / (N : ℝ) ^ 2) + c₀ / (N : ℝ) ^ 2 = (L + 1) * c₀ / (N : ℝ) ^ 2 := by ring
    have h3 : (L + 1) * c₀ ≤ c := by
      have := mul_le_mul_of_nonneg_left hc₀_le (by linarith : 0 ≤ L + 1)
      have hLp : L + 1 ≠ 0 := by linarith
      rwa [mul_div_cancel₀ _ hLp] at this
    have h4 : (L + 1) * c₀ / (N : ℝ) ^ 2 ≤ c / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h3 (by positivity)
    linarith
  obtain ⟨π, hπ⟩ := hstab N hN α hsum
    (gaugeLeftPert N γ ℓ s γHat sHat)
    (gaugeDiagPert N γ ℓ s γHat sHat)
    (gaugeRightPert N γ ℓ s γHat sHat) hε_lt_cN
  have hmat := nonuniformGaugeCapMat_eq_perturbedCornerToeplitz (s := s) hN hγ0 hℓ0 γHat sHat
  dsimp only at hmat
  have hη_neg : η < 0 := by
    have : 1 < Real.exp (γ * ℓ) := Real.one_lt_exp_iff.mpr (mul_pos hγ hℓ)
    dsimp [η]
    exact mul_neg_of_pos_of_neg (div_pos hγ hs) (div_neg_of_pos_of_neg zero_lt_one (by linarith))
  let σFun : Fin N → Fin N := fun k ↦ if hk : k.1 = 0 then k else ⟨N - k.1, by omega⟩
  have hσ_invol : Function.Involutive σFun := by
    intro k
    by_cases hk : k.1 = 0
    · have h1 : σFun k = k := by dsimp only [σFun]; simp only [hk, ↓reduceDIte]
      rw [h1, h1]
    · have h1 : σFun k = ⟨N - k.1, by omega⟩ := by
        dsimp only [σFun]; simp only [hk, ↓reduceDIte]
      have hne : N - k.1 ≠ 0 := by omega
      have h2 : σFun ⟨N - k.1, by omega⟩ = ⟨N - (N - k.1), by omega⟩ := by
        dsimp only [σFun]; simp only [hne, ↓reduceDIte]
      rw [h1, h2]
      ext; dsimp; omega
  let σ : Equiv.Perm (Fin N) := hσ_invol.toPerm σFun
  refine ⟨σ.trans π, fun k hk ↦ ?_⟩
  let k' : Fin N := σ k
  have hk'_val : k'.1 = N - k.1 := by
    dsimp [k', σ, σFun]
    simp only [hk, ↓reduceDIte, Fin.val_mk]
  have hk' : k'.1 ≠ 0 := by rw [hk'_val]; omega
  obtain ⟨hx_ne, hmv, heig, hq, C, hC, hdec⟩ := hπ k' hk'
  have heig_eq : gaugeEig N γ ℓ s k = signedUnperturbedEig N η α β k' := by
    rw [gaugeEig_eq_unperturbedEig hγ0 hℓ0 hs k, unperturbedEig_of_ne_zero N η α β hk]
    have hnot : ¬ 0 < η := not_lt.mpr (le_of_lt hη_neg)
    simp only [signedUnperturbedEig_def, hk', hnot, ↓reduceIte]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((N - k.1 : ℕ) : ℝ) = (N : ℝ) - (k.1 : ℝ) := by
      simp [Nat.cast_sub (le_of_lt k.2)]
    have hang : Real.pi * (k'.1 : ℝ) / (N : ℝ) = Real.pi - Real.pi * (k.1 : ℝ) / (N : ℝ) := by
      rw [hk'_val, hcast]
      calc Real.pi * ((N : ℝ) - (k.1 : ℝ)) / (N : ℝ)
          = Real.pi * ((N : ℝ) / (N : ℝ)) - Real.pi * (k.1 : ℝ) / (N : ℝ) := by ring
        _ = Real.pi - Real.pi * (k.1 : ℝ) / (N : ℝ) := by rw [div_self hN0]; ring
    rw [hang, Real.cos_pi_sub]
    ring
  rw [← hmat] at hmv
  rw [← heig_eq] at heig
  exact ⟨_, _, C, hx_ne, hmv, heig, hq, hC, hdec⟩

end NonuniformGaugeCap

end Papers.arxiv_2308_06124
