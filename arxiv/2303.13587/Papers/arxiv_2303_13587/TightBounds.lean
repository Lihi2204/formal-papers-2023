module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruge Lin, "Entanglement Trajectory and its
   Boundary", arXiv:2303.13587v5, https://arxiv.org/abs/2303.13587, DOI:
   https://doi.org/10.22331/q-2024-03-14-1282. Original paper copyright (c) 2023 Ruge Lin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13587.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Tight Spectral, Entropy, Gap, Shor, and Rényi Trajectory Bounds

Formalizes the tight spectral bounds, tight von Neumann entropy lower/upper bounds (`f₁`, `f₂`,
piecewise, `f₃Exact`, `f₃`), pre-SWAP and post-SWAP semi-classical Shor spectra and curves (with
the trace erratum `shor_postSwap_literal_trace_ne_one` at line 151 and figure-caption erratum
`tightLowerPiecewise_three_two_fifths_ne` at line 87), tight entanglement gap bounds (`g₁`, `g₂`,
`g₃Exact`, `g₃`), and Rényi entropy continuity, differentiability, monotonicity, and boundary limits
(`d → 0⁺`, `d → 1`, `d → ∞`) for Ruge Lin's paper *Entanglement Trajectory and its Boundary*
(`arXiv:2303.13587v5`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `Papers.«arxiv-2303.13587»`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_13587

open Filter
open scoped BigOperators ComplexOrder Matrix Topology

/-! ### Private Spectral, Smoothing, and Diagonal Witness Helpers -/

private lemma sum_eigenvalues_eq_one {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.IsDensityMatrix) : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
  simpa [hρ.trace] using (congr_arg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues).symm
private lemma sum_eigenvalues₀_eq_one {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.IsDensityMatrix) : ∑ i, hρ.isHermitian.eigenvalues₀ i = 1 :=
  (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦
    (hρ.isHermitian.eigenvalues_apply_equivOfCardEq i).symm).trans (sum_eigenvalues_eq_one hρ)
private lemma sum_erase_zero_eigenvalues₀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, hρ.isHermitian.eigenvalues₀ i =
      1 - dominantEigenvalue ρ hρ.isHermitian := by
  have h := sum_eigenvalues₀_eq_one hρ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, Fintype.card_pos⟩),
    ← dominantEigenvalue_def] at h; linarith
private lemma vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ {α : Type*} [Fintype α]
    [DecidableEq α] {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) :
    ρ.vonNeumannEntropy = ∑ i, Real.negMulLog (hρ.eigenvalues₀ i) :=
  hρ.vonNeumannEntropy_eq_sum_negMulLog.trans (Fintype.sum_equiv (Fintype.equivOfCardEq
    (Fintype.card_fin _)) _ _ fun i ↦ by rw [hρ.eigenvalues_apply_equivOfCardEq]).symm
private lemma negMulLog_le_neg_mul_log_of_le {x L : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) :
    -(x * Real.log L) ≤ Real.negMulLog x := by
  rcases eq_or_lt_of_le hx with rfl | hp; · simp
  rw [Real.negMulLog, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hp hxL) hx)
private lemma negMulLog_add_le_of_sum_eq {a b u v : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) (hav : a ≤ v)
    (hsum : a + b = u + v) :
    Real.negMulLog u + Real.negMulLog v ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases eq_or_lt_of_le (hua.trans hav) with huv | huv
  · simp [show a = u by linarith, show b = u by linarith, huv]
  set t := (v - a) / (v - u); have hvu : 0 < v - u := sub_pos.mpr huv
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hav) hvu.le
  have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hvu).mpr (sub_le_sub_left hua v))
  have hc := Real.convexOn_mul_log.2 hu (hu.trans huv.le) ht₀ ht₁ (by ring)
  have hd := Real.convexOn_mul_log.2 hu (hu.trans huv.le) ht₁ ht₀ (by ring)
  rw [show t • u + (1 - t) • v = a by simp [smul_eq_mul, t]; field_simp [hvu.ne']; ring] at hc
  rw [show (1 - t) • u + t • v = b by
    rw [show b = u + v - a by linarith]; simp [smul_eq_mul, t]; field_simp [hvu.ne']; ring] at hd
  simp only [smul_eq_mul, Real.negMulLog, neg_mul] at hc hd ⊢; linarith
private lemma sum_update_pair {m : ℕ} {i₀ j₀ : Fin m} (hij : i₀ ≠ j₀) (f : ℝ → ℝ) (a b : ℝ)
    (c : Fin m → ℝ) : (∑ k : Fin m, f (if k = i₀ then a else if k = j₀ then b else c k)) =
      f a + f b + (∑ k : Fin m, f (c k) - f (c i₀) - f (c j₀)) := by
  have hs (x y : ℝ) : ∑ k : Fin m, f (if k = i₀ then x else if k = j₀ then y else c k) =
      f x + f y + ∑ k ∈ (Finset.univ.erase i₀).erase j₀, f (c k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩), ← add_assoc]
    exact congrArg₂ (· + ·) (by simp [hij.symm]) (Finset.sum_congr rfl fun k hk ↦ by
      simp only [Finset.mem_erase] at hk; simp [hk.1, hk.2.1])
  linarith [hs a b, hs (c i₀) (c j₀), show ∑ k, f (c k) = ∑ k,
    f (if k = i₀ then c i₀ else if k = j₀ then c j₀ else c k) from Finset.sum_congr rfl fun k _ ↦
      by by_cases h1 : k = i₀ <;> by_cases h2 : k = j₀ <;> simp [h1, h2, hij.symm]]
private lemma smoothing_step_aux {m : ℕ} {L : ℝ} :
    ∀ n : ℕ, ∀ ν : Fin m → ℝ, (Finset.univ.filter fun i : Fin m ↦ 0 < ν i ∧ ν i < L).card = n →
      (∀ i, 0 ≤ ν i ∧ ν i ≤ L) → ∑ i, ν i = 1 → ∃ μ' : Fin m → ℝ, (∀ i, 0 ≤ μ' i ∧ μ' i ≤ L) ∧
        ∑ i, μ' i = 1 ∧ (Finset.univ.filter fun i : Fin m ↦ 0 < μ' i ∧ μ' i < L).card ≤ 1 ∧
        ∑ i, Real.negMulLog (μ' i) ≤ ∑ i, Real.negMulLog (ν i) := by
  classical
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro ν hn hνmem hνsum; by_cases hn1 : n ≤ 1; · exact ⟨ν, hνmem, hνsum, hn ▸ hn1, le_rfl⟩
    obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := Finset.one_lt_card.mp (hn.symm ▸ Nat.lt_of_not_le hn1)
    wlog hle : ν i₀ ≤ ν j₀ generalizing i₀ j₀
    · exact this j₀ hj₀ i₀ hi₀ hij₀.symm (le_of_not_ge hle)
    have hi₀' := (Finset.mem_filter.mp hi₀).2; have hj₀' := (Finset.mem_filter.mp hj₀).2
    set δ := min (ν i₀) (L - ν j₀); have hδ : 0 < δ := lt_min hi₀'.1 (sub_pos.mpr hj₀'.2)
    let ν' : Fin m → ℝ :=
      fun k ↦ if k = i₀ then ν i₀ - δ else if k = j₀ then ν j₀ + δ else ν k
    have hν'mem (k) : 0 ≤ ν' k ∧ ν' k ≤ L := by
      have hk := hνmem k; dsimp [ν']
      split_ifs <;> exact ⟨by linarith [min_le_left (ν i₀) (L - ν j₀), (hνmem j₀).1, hk.1, hδ.le],
        by linarith [min_le_right (ν i₀) (L - ν j₀), (hνmem i₀).2, hk.2, hδ.le]⟩
    have hν'sum : ∑ k, ν' k = 1 := by
      have h1 := sum_update_pair hij₀ (fun x ↦ x) (ν i₀ - δ) (ν j₀ + δ) ν
      change ∑ k, ν' k = _ at h1; linarith
    have hν'ent : ∑ k, Real.negMulLog (ν' k) ≤ ∑ k, Real.negMulLog (ν k) := by
      have h1 := sum_update_pair hij₀ Real.negMulLog (ν i₀ - δ) (ν j₀ + δ) ν
      change ∑ k, Real.negMulLog (ν' k) = _ at h1
      linarith [negMulLog_add_le_of_sum_eq (sub_nonneg.mpr (min_le_left _ _)) (sub_le_self _
        hδ.le) (hle.trans (le_add_of_nonneg_right hδ.le)) (by ring : ν i₀ + ν j₀ = _)]
    have hsub : (Finset.univ.filter fun k : Fin m ↦ 0 < ν' k ∧ ν' k < L).card < n := by
      rw [← hn]; refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hss ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ν'] at hk ⊢
        split_ifs at hk with h1 h2 <;> [exact h1 ▸ hi₀'; exact h2 ▸ hj₀'; exact hk]
      · rcases min_cases (ν i₀) (L - ν j₀) with ⟨h, _⟩ | ⟨h, _⟩
        · have hi := Finset.mem_filter.mp (hss hi₀); simp [ν', show δ = ν i₀ from h] at hi
        · have hj := Finset.mem_filter.mp (hss hj₀)
          simp [ν', hij₀.symm, show δ = L - ν j₀ from h] at hj
    obtain ⟨μ', hm1, hm2, hm3, hm4⟩ := ih _ hsub ν' rfl hν'mem hν'sum
    exact ⟨μ', hm1, hm2, hm3, hm4.trans hν'ent⟩
private lemma isHermitian_diagonal_ofReal {α : Type*} [DecidableEq α] (v : α → ℝ) :
    (Matrix.diagonal fun a ↦ (v a : ℂ)).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint]
private lemma isDensityMatrix_diagonal_equiv {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) {d : Fin (Fintype.card α) → ℝ} (hnn : ∀ i, 0 ≤ d i)
    (hsum : ∑ i, d i = 1) : (Matrix.diagonal fun a ↦ (d (e a) : ℂ)).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_diagonal_iff.mpr fun a ↦ by simp [hnn (e a)],
    by rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, Fintype.sum_equiv e _ d (fun _ ↦ rfl),
      hsum, Complex.ofReal_one]⟩
private lemma eigenvalues₀_diagonal_equiv_of_antitone {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) {d : Fin (Fintype.card α) → ℝ} (hd : Antitone d) :
    (isHermitian_diagonal_ofReal fun a ↦ d (e a)).eigenvalues₀ = d := by
  let D : Matrix α α ℂ := Matrix.diagonal fun a ↦ (d (e a) : ℂ)
  have hD := isHermitian_diagonal_ofReal fun a ↦ d (e a)
  refine List.ofFn_inj.mp ?_
  rw [← hD.sort_roots_charpoly_eq_eigenvalues₀, show D.charpoly.roots.map RCLike.re =
      Multiset.map d Finset.univ.val by
    rw [show D.charpoly = ((Finset.univ.val.map fun i ↦ (d i : ℂ)).map
        fun a ↦ Polynomial.X - Polynomial.C a).prod by
      rw [Matrix.charpoly_diagonal, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
      exact Fintype.prod_equiv e _ _ fun _ ↦ rfl, Polynomial.roots_multiset_prod_X_sub_C,
      Multiset.map_map]; rfl, Fin.univ_val_map, Multiset.coe_sort]
  exact List.mergeSort_of_pairwise (by
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise, List.sortedGE_iff_antitone_get]
    intro i j hij; simpa using hd (by simpa using hij))
private lemma twoStepDiag_spec {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) (e : α ≃ Fin (Fintype.card α)) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hm2 : 2 ≤ m) (hm : m ≤ Fintype.card α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hsum : (k : ℝ) * a + ((m : ℝ) - k) * b = 1) :
    let d : Fin (Fintype.card α) → ℝ :=
      fun i ↦ if i.val < k then a else if i.val < m then b else 0
    let ρ : Matrix α α ℂ := Matrix.diagonal fun x ↦ (d (e x) : ℂ)
    ∃ hρ : ρ.IsDensityMatrix, dominantEigenvalue ρ hρ.isHermitian = a ∧
      subdominantEigenvalue hα ρ hρ.isHermitian = (if 2 ≤ k then a else b) ∧
      ρ.vonNeumannEntropy = (k : ℝ) * Real.negMulLog a + ((m : ℝ) - k) * Real.negMulLog b := by
  intro d ρ
  have hd_anti : Antitone d := fun i j hij ↦ by
    dsimp [d]; split_ifs <;> first | exact le_rfl | exact hba | exact hb | exact ha | omega
  have hd_nn (i) : 0 ≤ d i := by dsimp [d]; split_ifs <;> first | exact le_rfl | assumption
  have hsum_fn (g : ℝ → ℝ) (hg0 : g 0 = 0) :
      ∑ i, g (d i) = (k : ℝ) * g a + ((m : ℝ) - k) * g b := by
    rw [Fin.sum_univ_eq_sum_range (fun x ↦ g (if x < k then a else if x < m then b else 0)),
      ← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hm,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkm,
      Finset.sum_eq_card_nsmul (b := g a) fun x hx ↦ by simp [(Finset.mem_Ico.mp hx).2],
      Finset.sum_eq_card_nsmul (b := g b) fun x hx ↦ by
        have h := Finset.mem_Ico.mp hx; simp [not_lt.mpr h.1, h.2],
      Finset.sum_eq_zero fun x hx ↦ by
        have h := Finset.mem_Ico.mp hx; simp [not_lt.mpr (hkm.trans h.1), not_lt.mpr h.1, hg0]]
    simp [Nat.cast_sub hkm]
  have heig := eigenvalues₀_diagonal_equiv_of_antitone e hd_anti
  refine ⟨isDensityMatrix_diagonal_equiv e hd_nn ((hsum_fn id rfl).trans hsum), ?_, ?_, ?_⟩
  · rw [dominantEigenvalue_def, heig]; simp [d, show 0 < k from hk]
  · rw [subdominantEigenvalue_def, heig]
    by_cases hk2 : 2 ≤ k <;>
      simp [d, hk2, show 1 < m from hm2, show 1 < k ↔ 2 ≤ k from by omega]
  · rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ (isHermitian_diagonal_ofReal _), heig]
    exact hsum_fn Real.negMulLog Real.negMulLog_zero
private lemma finTwoStepDiag_spec {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hsum : a + ((n : ℝ) - 1) * b = 1) :
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let ρ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal fun i : Fin n ↦ ((if i.val = 0 then a else b : ℝ) : ℂ)
    ∃ hρ : ρ.IsDensityMatrix, dominantEigenvalue ρ hρ.isHermitian = a ∧
      subdominantEigenvalue (by simpa using hn) ρ hρ.isHermitian = b ∧
      ρ.vonNeumannEntropy = Real.negMulLog a + ((n : ℝ) - 1) * Real.negMulLog b := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; let e := finCongr (Fintype.card_fin n).symm
  rw [show (Matrix.diagonal fun i : Fin n ↦ ((if i.val = 0 then a else b : ℝ) : ℂ)) =
      Matrix.diagonal fun x : Fin n ↦ (((fun i : Fin (Fintype.card (Fin n)) ↦
        if i.val < 1 then a else if i.val < n then b else 0) (e x) : ℝ) : ℂ) by
    congr 1; ext i; dsimp only; by_cases h0 : i.val = 0 <;> simp [h0, i.isLt, e]]
  simpa using twoStepDiag_spec (by simpa using hn) e (k := 1) (m := n) le_rfl (by omega)
    hn (by simp) ha hb hba (by simpa using hsum)
private lemma binaryWitness_spec {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) {lam₀ : ℝ} (hlo : 1 / 2 ≤ lam₀) (hhi : lam₀ ≤ 1) :
    ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix), dominantEigenvalue ρ hρ.isHermitian = lam₀ ∧
      subdominantEigenvalue hα ρ hρ.isHermitian = 1 - lam₀ ∧
      ρ.vonNeumannEntropy = tightLowerBinary lam₀ := by
  obtain ⟨hρ, h0, h1, hent⟩ := twoStepDiag_spec hα (Fintype.equivOfCardEq
    (Fintype.card_fin _)).symm (k := 1) (m := 2) (a := lam₀) (b := 1 - lam₀)
    le_rfl (by omega) le_rfl hα (by linarith) (by linarith) (by linarith) (by norm_num)
  exact ⟨_, hρ, h0, by simpa using h1,
    by rw [hent, tightLowerBinary_apply, Real.negMulLog, Real.negMulLog]; norm_num; ring⟩
private lemma flatWitness_spec {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {w : ℕ}
    (hw : 2 ≤ w) (hwα : w ≤ Fintype.card α) :
    ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix), dominantEigenvalue ρ hρ.isHermitian = (w : ℝ)⁻¹
      ∧ subdominantEigenvalue (hw.trans hwα) ρ hρ.isHermitian = (w : ℝ)⁻¹ ∧
      ρ.vonNeumannEntropy = tightLowerFlat (w : ℝ)⁻¹ := by
  have hw_pos : (0 : ℝ) < w := by positivity
  obtain ⟨hρ, h0, h1, hent⟩ := twoStepDiag_spec (hw.trans hwα) (Fintype.equivOfCardEq
    (Fintype.card_fin _)).symm (k := w) (m := w) (a := (w : ℝ)⁻¹) (b := (w : ℝ)⁻¹)
    (by omega) le_rfl hw hwα (inv_nonneg.mpr hw_pos.le) (inv_nonneg.mpr hw_pos.le) le_rfl
    (by field_simp [hw_pos.ne']; ring)
  exact ⟨_, hρ, h0, by simpa using h1,
    by rw [hent, tightLowerFlat_apply, Real.negMulLog]; field_simp [hw_pos.ne']; ring⟩
private lemma spikeWitness_spec {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) {lam₀ : ℝ} (hlo : (Fintype.card α : ℝ)⁻¹ ≤ lam₀) (hhi : lam₀ ≤ 1) :
    ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix), dominantEigenvalue ρ hρ.isHermitian = lam₀ ∧
      subdominantEigenvalue hα ρ hρ.isHermitian = (1 - lam₀) / ((Fintype.card α : ℝ) - 1) ∧
      ρ.vonNeumannEntropy = tightUpperExact (Fintype.card α) lam₀ := by
  have hm_pos : (0 : ℝ) < Fintype.card α := by positivity
  have hm1 : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card α := Nat.cast_le.mpr hα; linarith
  have htail : (1 - lam₀) / ((Fintype.card α : ℝ) - 1) ≤ lam₀ := by
    rw [div_le_iff₀ hm1]
    nlinarith [mul_le_mul_of_nonneg_left hlo hm_pos.le, mul_inv_cancel₀ hm_pos.ne']
  obtain ⟨hρ, h0, h1, hent⟩ := twoStepDiag_spec hα (Fintype.equivOfCardEq
    (Fintype.card_fin _)).symm (k := 1) (m := Fintype.card α) (a := lam₀)
    (b := (1 - lam₀) / ((Fintype.card α : ℝ) - 1)) le_rfl (by omega) hα le_rfl
    ((inv_pos.mpr hm_pos).le.trans hlo) (div_nonneg (sub_nonneg.mpr hhi) hm1.le) htail
    (by field_simp [hm1.ne']; ring)
  exact ⟨_, hρ, h0, by simpa using h1, by
    rw [hent, tightUpperExact_apply, Real.negMulLog, Real.negMulLog]; field_simp [hm1.ne']; ring⟩

/-! ### Section 1: Basic Spectral and Entropy Bounds -/

/-- Dominant eigenvalue lower bound `|α|⁻¹ ≤ λ₀` for any density matrix on nonempty `α`. -/
theorem inv_card_le_dominantEigenvalue {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    (Fintype.card α : ℝ)⁻¹ ≤ dominantEigenvalue ρ hρ.isHermitian := by
  refine (inv_le_iff_one_le_mul₀' (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_
  simpa [sum_eigenvalues_eq_one hρ] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    eigenvalues_le_dominantEigenvalue hρ.isHermitian i

/-- Dominant eigenvalue upper bound `λ₀ ≤ 1` for any density matrix. -/
theorem dominantEigenvalue_le_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) : dominantEigenvalue ρ hρ.isHermitian ≤ 1 := by
  rw [dominantEigenvalue_def, ← sum_eigenvalues₀_eq_one hρ]
  exact Finset.single_le_sum (fun i _ ↦ hρ.posSemidef.eigenvalues₀_nonneg i) (Finset.mem_univ _)

/-- Von Neumann entropy lies in `[0, ln |α|]` for every density matrix. -/
theorem vonNeumannEntropy_mem_Icc {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.IsDensityMatrix) :
    0 ≤ ρ.vonNeumannEntropy ∧ ρ.vonNeumannEntropy ≤ Real.log (Fintype.card α) :=
  ⟨hρ.vonNeumannEntropy_nonneg, hρ.vonNeumannEntropy_le_log_card⟩

/-! ### Section 2: Tight Entropy Lower Bounds (`f₁`, `f₂`, and Piecewise) -/

/-- Tight binary lower bound `f₁(λ₀) ≤ E(ρ)` for every density matrix `ρ`. -/
theorem tightLowerBinary_le_vonNeumannEntropy {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    tightLowerBinary (dominantEigenvalue ρ hρ.isHermitian) ≤ ρ.vonNeumannEntropy := by
  set lam₀ := dominantEigenvalue ρ hρ.isHermitian
  rcases eq_or_lt_of_le (dominantEigenvalue_le_one hρ) with h1 | hlt1
  · have h1' : lam₀ = 1 := h1; simp [tightLowerBinary_apply, h1', hρ.vonNeumannEntropy_nonneg]
  have hrem := sum_erase_zero_eigenvalues₀ hρ
  have htail := Finset.sum_le_sum fun i (hi : i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩) ↦
    negMulLog_le_neg_mul_log_of_le (hρ.posSemidef.eigenvalues₀_nonneg i)
      (hrem ▸ Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues₀_nonneg j) hi)
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hrem] at htail
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ hρ.isHermitian,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, Fintype.card_pos⟩), ← dominantEigenvalue_def,
    tightLowerBinary_apply, Real.negMulLog, neg_mul]; linarith

/-- Tight flat lower bound `f₂(λ₀) ≤ E(ρ)` for every density matrix `ρ`. -/
theorem tightLowerFlat_le_vonNeumannEntropy {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    tightLowerFlat (dominantEigenvalue ρ hρ.isHermitian) ≤ ρ.vonNeumannEntropy := by
  set lam₀ := dominantEigenvalue ρ hρ.isHermitian
  rw [tightLowerFlat_apply, vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ hρ.isHermitian,
    show -Real.log lam₀ = ∑ i, -(hρ.isHermitian.eigenvalues₀ i * Real.log lam₀) by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, sum_eigenvalues₀_eq_one hρ, one_mul]]
  exact Finset.sum_le_sum fun i _ ↦ negMulLog_le_neg_mul_log_of_le
    (hρ.posSemidef.eigenvalues₀_nonneg i) (eigenvalues₀_le_dominantEigenvalue hρ.isHermitian i)

/-- Tight piecewise lower bound on `[w⁻¹, (w - 1)⁻¹]` for integer `w ≥ 2`. -/
theorem tightLowerPiecewise_le_vonNeumannEntropy {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) {w : ℕ} (hw : 2 ≤ w)
    (hlo : (w : ℝ)⁻¹ ≤ dominantEigenvalue ρ hρ.isHermitian)
    (hhi : dominantEigenvalue ρ hρ.isHermitian ≤ ((w : ℝ) - 1)⁻¹) :
    tightLowerPiecewise w (dominantEigenvalue ρ hρ.isHermitian) ≤ ρ.vonNeumannEntropy := by
  set lam₀ := dominantEigenvalue ρ hρ.isHermitian
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by have : (2 : ℝ) ≤ w := Nat.cast_le.mpr hw; linarith
  have hw_pos : (0 : ℝ) < w := by positivity
  rcases eq_or_lt_of_le hhi with htop | hlt
  · rw [show tightLowerPiecewise w lam₀ = tightLowerFlat lam₀ by
      rw [tightLowerPiecewise_apply, tightLowerFlat_apply, htop, mul_inv_cancel₀ hw1.ne']; ring]
    exact tightLowerFlat_le_vonNeumannEntropy hρ
  obtain ⟨μ', hμ'mem, hμ'sum, hμ'card, hμ'ent⟩ := smoothing_step_aux (L := lam₀) _
    hρ.isHermitian.eigenvalues₀ rfl (fun i ↦ ⟨hρ.posSemidef.eigenvalues₀_nonneg i,
      eigenvalues₀_le_dominantEigenvalue hρ.isHermitian i⟩) (sum_eigenvalues₀_eq_one hρ)
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ hρ.isHermitian]; refine le_trans ?_ hμ'ent
  let A := Finset.univ.filter fun i : Fin (Fintype.card α) ↦ μ' i = lam₀
  let B := Finset.univ.filter fun i : Fin (Fintype.card α) ↦ 0 < μ' i ∧ μ' i < lam₀
  have hsplit (g : ℝ → ℝ) (hg0 : g 0 = 0) :
      ∑ i, g (μ' i) = (A.card : ℝ) * g lam₀ + ∑ i ∈ B, g (μ' i) := by
    rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B)) fun i _ hi ↦ ?_,
      Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [A, B, Finset.mem_filter] at h1 h2; linarith),
      Finset.sum_congr rfl fun i hi ↦ by simp only [A, Finset.mem_filter] at hi; rw [hi.2],
      Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and,
      not_lt, A, B] at hi
    rcases eq_or_lt_of_le (hμ'mem i).1 with h0 | hp; · rw [← h0, hg0]
    · exact False.elim (hi.1 (le_antisymm (hμ'mem i).2 (hi.2 hp)))
  have hsum_s : ∑ i, μ' i = (A.card : ℝ) * lam₀ + ∑ i ∈ B, μ' i := hsplit id rfl
  have hent_s := hsplit Real.negMulLog Real.negMulLog_zero
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hμ'card with hB0 | hB1
  · have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
    have hmul : (A.card : ℝ) * lam₀ = 1 := by
      rw [hBe, Finset.sum_empty, add_zero] at hsum_s; linarith
    have hA : (0 : ℝ) < A.card :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmul)
    have hinv : lam₀ = (A.card : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have hAw : A.card = w := by
      have h1 : A.card ≤ w := Nat.cast_le.mp ((inv_le_inv₀ hw_pos hA).mp (hinv ▸ hlo))
      have h2 : (w : ℝ) - 1 < A.card := (inv_lt_inv₀ hA hw1).mp (hinv ▸ hlt)
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega)] at h2; have := Nat.cast_lt.mp h2; omega
    rw [hent_s, hBe, Finset.sum_empty (f := fun i ↦ Real.negMulLog (μ' i)), add_zero,
      tightLowerPiecewise_apply, show 1 - ((w : ℝ) - 1) * lam₀ = lam₀ by
        rw [hinv, hAw]; field_simp [hw_pos.ne']; ring, hAw, Real.negMulLog]
    exact le_of_eq (by ring)
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hB1; have hB_eq : B = {j} := hj
    have hjB : 0 < μ' j ∧ μ' j < lam₀ :=
      (Finset.mem_filter.mp (show j ∈ B from hB_eq ▸ Finset.mem_singleton_self j)).2
    have hsum_j : (A.card : ℝ) * lam₀ + μ' j = 1 := by
      rw [hB_eq, Finset.sum_singleton] at hsum_s; linarith
    have hlt_w : A.card < w := Nat.cast_lt.mp ((mul_inv_lt_iff₀ hw_pos).mp (by
      have := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg A.card); linarith [hjB.1])
      |>.trans_eq (one_mul _))
    have hgt_w1 : w - 1 < A.card + 1 := by
      have hm := mul_lt_mul_of_pos_right ((by linarith [hjB.2] : (1 : ℝ) < ((A.card : ℝ) + 1) *
        lam₀).trans_le (mul_le_mul_of_nonneg_left hlt.le (by positivity))) hw1
      rw [mul_assoc, inv_mul_cancel₀ hw1.ne', mul_one, one_mul, ← Nat.cast_one,
        ← Nat.cast_sub (by omega), ← Nat.cast_add] at hm; exact Nat.cast_lt.mp hm
    have hA_c : (A.card : ℝ) = (w : ℝ) - 1 := by
      rw [show A.card = w - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hent_s, hB_eq, Finset.sum_singleton, hA_c, show μ' j = 1 - ((w : ℝ) - 1) * lam₀ by
      rw [hA_c] at hsum_j; linarith, tightLowerPiecewise_apply, Real.negMulLog, Real.negMulLog]
    exact le_of_eq (by ring)

/-- For `0 < λ₀ ≤ 1/2`, `f₁(λ₀) ≤ f₂(λ₀)`. -/
theorem tightLowerBinary_le_tightLowerFlat_of_le_half {lam₀ : ℝ} (hpos : 0 < lam₀)
    (hle : lam₀ ≤ 1 / 2) : tightLowerBinary lam₀ ≤ tightLowerFlat lam₀ := by
  rw [tightLowerBinary_apply, tightLowerFlat_apply]
  have := Real.log_le_log hpos (by linarith : lam₀ ≤ 1 - lam₀); nlinarith

/-- For `1/2 ≤ λ₀ ≤ 1`, `f₂(λ₀) ≤ f₁(λ₀)`. -/
theorem tightLowerFlat_le_tightLowerBinary_of_half_le {lam₀ : ℝ} (hle : 1 / 2 ≤ lam₀)
    (hle1 : lam₀ ≤ 1) : tightLowerFlat lam₀ ≤ tightLowerBinary lam₀ := by
  rw [tightLowerFlat_apply, tightLowerBinary_apply]
  rcases eq_or_lt_of_le hle1 with rfl | hlt; · simp
  have := Real.log_le_log (sub_pos.mpr hlt) (by linarith : 1 - lam₀ ≤ lam₀); nlinarith

/-- Explicit rank-2 diagonal density matrix achieving `f₁(λ₀)` for `1/2 ≤ λ₀ ≤ 1`. -/
theorem exists_densityMatrix_vonNeumannEntropy_eq_tightLowerBinary {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (hα : 2 ≤ Fintype.card α) {lam₀ : ℝ} (hlo : 1 / 2 ≤ lam₀)
    (hhi : lam₀ ≤ 1) : ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix),
      dominantEigenvalue ρ hρ.isHermitian = lam₀ ∧ ρ.vonNeumannEntropy = tightLowerBinary lam₀ :=
  let ⟨ρ, hρ, h0, _, he⟩ := binaryWitness_spec hα hlo hhi; ⟨ρ, hρ, h0, he⟩

/-- Any density matrix `ρ` with `ρ.rank = 2` attains `E(ρ) = f₁(λ₀)`. -/
theorem vonNeumannEntropy_eq_tightLowerBinary_of_rank_two {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    (hrk : ρ.rank = 2) :
    ρ.vonNeumannEntropy = tightLowerBinary (dominantEigenvalue ρ hρ.isHermitian) := by
  have hcard2 : 2 ≤ Fintype.card α := by
    rw [← hrk, hρ.isHermitian.rank_eq_card_non_zero_eigs]
    exact Fintype.card_subtype_le _
  have h0tail (k : Fin (Fintype.card α)) (hk : 2 ≤ (k : ℕ)) :
      hρ.isHermitian.eigenvalues₀ k = 0 :=
    (hρ.posSemidef.rank_le_iff_eigenvalues₀_eq_zero 2).mp hrk.le k hk
  let i0 : Fin (Fintype.card α) := ⟨0, Fintype.card_pos⟩
  let i1 : Fin (Fintype.card α) := ⟨1, by omega⟩
  have hi01 : i1 ∈ Finset.univ.erase i0 :=
    Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp [i0, i1]), Finset.mem_univ _⟩
  have h1sub : hρ.isHermitian.eigenvalues₀ i1 = 1 - dominantEigenvalue ρ hρ.isHermitian := by
    have hrem := sum_erase_zero_eigenvalues₀ hρ
    rw [Finset.sum_eq_single i1 (fun k hk hne ↦ h0tail k (by
      have hk0 : (k : ℕ) ≠ 0 := fun hz ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hz)
      have hk1 : (k : ℕ) ≠ 1 := fun ho ↦ hne (Fin.ext ho)
      omega)) (fun h ↦ absurd hi01 h)] at hrem
    exact hrem
  have hent_rem : ∑ i ∈ Finset.univ.erase i0,
      Real.negMulLog (hρ.isHermitian.eigenvalues₀ i) =
      Real.negMulLog (1 - dominantEigenvalue ρ hρ.isHermitian) := by
    rw [← h1sub]
    refine Finset.sum_eq_single i1 (fun k hk hne ↦ ?_) (fun h ↦ absurd hi01 h)
    have hk0 : (k : ℕ) ≠ 0 := fun hz ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hz)
    have hk1 : (k : ℕ) ≠ 1 := fun ho ↦ hne (Fin.ext ho)
    rw [h0tail k (by omega), Real.negMulLog_zero]
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ hρ.isHermitian,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hent_rem, ← dominantEigenvalue_def,
    tightLowerBinary_apply, Real.negMulLog, Real.negMulLog]; ring

/-- For `λ₀ < 1`, equality `E(ρ) = f₁(λ₀)` holds if and only if `ρ.rank = 2`. -/
theorem vonNeumannEntropy_eq_tightLowerBinary_iff {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    (hlt : dominantEigenvalue ρ hρ.isHermitian < 1) :
    ρ.vonNeumannEntropy = tightLowerBinary (dominantEigenvalue ρ hρ.isHermitian) ↔
      ρ.rank = 2 := by
  refine ⟨fun heq ↦ ?_, vonNeumannEntropy_eq_tightLowerBinary_of_rank_two hρ⟩
  have hcard2 : 2 ≤ Fintype.card α := by
    by_contra! hlt_c
    have h1 : Fintype.card α = 1 := by have := Fintype.card_pos (α := α); omega
    have hsum := sum_eigenvalues₀_eq_one hρ
    rw [Finset.sum_eq_single ⟨0, Fintype.card_pos⟩ (fun i _ hi ↦ absurd (Fin.ext (by omega)) hi)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum
    rw [dominantEigenvalue_def] at hlt; linarith
  have h2rk : 2 ≤ ρ.rank := by
    by_contra! hlt_r
    have h0 (i : Fin (Fintype.card α)) (hi : 1 ≤ (i : ℕ)) :
        hρ.isHermitian.eigenvalues₀ i = 0 :=
      (hρ.posSemidef.rank_le_iff_eigenvalues₀_eq_zero 1).mp (by omega) i hi
    have hsum := sum_eigenvalues₀_eq_one hρ
    rw [Finset.sum_eq_single ⟨0, Fintype.card_pos⟩ (fun i _ hi ↦ h0 i (Nat.pos_of_ne_zero
      fun hz ↦ hi (Fin.ext hz))) (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum
    rw [dominantEigenvalue_def] at hlt; linarith
  refine le_antisymm ?_ h2rk
  by_contra! hgt
  obtain ⟨k, hk2, hkne⟩ : ∃ k : Fin (Fintype.card α),
      2 ≤ (k : ℕ) ∧ hρ.isHermitian.eigenvalues₀ k ≠ 0 := by
    by_contra! hall
    exact hgt.not_ge ((hρ.posSemidef.rank_le_iff_eigenvalues₀_eq_zero 2).mpr hall)
  set lam₀ := dominantEigenvalue ρ hρ.isHermitian
  let i0 : Fin (Fintype.card α) := ⟨0, Fintype.card_pos⟩
  let i1 : Fin (Fintype.card α) := ⟨1, by omega⟩
  have hk_pos : 0 < hρ.isHermitian.eigenvalues₀ k :=
    lt_of_le_of_ne (hρ.posSemidef.eigenvalues₀_nonneg k) hkne.symm
  have hi1_pos : 0 < hρ.isHermitian.eigenvalues₀ i1 :=
    hk_pos.trans_le (hρ.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp [i1]; omega)))
  have hk_mem : k ∈ Finset.univ.erase i0 :=
    Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by dsimp [i0]; omega), Finset.mem_univ _⟩
  have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
    Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by dsimp [i0, i1]; omega), Finset.mem_univ _⟩
  have hne1k : i1 ≠ k := Fin.ext_iff.not.mpr (by dsimp [i1]; omega)
  have hi1_lt : hρ.isHermitian.eigenvalues₀ i1 < 1 - lam₀ := by
    have hrem := sum_erase_zero_eigenvalues₀ hρ
    rw [← Finset.add_sum_erase _ _ hi1_mem] at hrem
    have hk_mem' : k ∈ (Finset.univ.erase i0).erase i1 :=
      Finset.mem_erase.mpr ⟨hne1k.symm, hk_mem⟩
    have hle_sum : hρ.isHermitian.eigenvalues₀ k ≤
        ∑ i ∈ (Finset.univ.erase i0).erase i1, hρ.isHermitian.eigenvalues₀ i :=
      Finset.single_le_sum (fun i _ ↦ hρ.posSemidef.eigenvalues₀_nonneg i) hk_mem'
    linarith
  have hstrict : -(hρ.isHermitian.eigenvalues₀ i1 * Real.log (1 - lam₀)) <
      Real.negMulLog (hρ.isHermitian.eigenvalues₀ i1) := by
    rw [Real.negMulLog, neg_mul]
    exact neg_lt_neg (mul_lt_mul_of_pos_left (Real.log_lt_log hi1_pos hi1_lt) hi1_pos)
  have hsum_lt := Finset.sum_lt_sum (s := Finset.univ.erase i0)
    (f := fun i ↦ -(hρ.isHermitian.eigenvalues₀ i * Real.log (1 - lam₀)))
    (g := fun i ↦ Real.negMulLog (hρ.isHermitian.eigenvalues₀ i))
    (fun i hi ↦ negMulLog_le_neg_mul_log_of_le (hρ.posSemidef.eigenvalues₀_nonneg i)
      ((sum_erase_zero_eigenvalues₀ hρ) ▸
        Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues₀_nonneg j) hi))
    ⟨i1, hi1_mem, hstrict⟩
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, sum_erase_zero_eigenvalues₀ hρ] at hsum_lt
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ hρ.isHermitian,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← dominantEigenvalue_def,
    tightLowerBinary_apply, Real.negMulLog, neg_mul] at heq
  linarith

/-- Explicit uniform rank-`w` diagonal density matrix achieving `f₂(w⁻¹)` for `2 ≤ w ≤ |α|`. -/
theorem exists_densityMatrix_vonNeumannEntropy_eq_tightLowerFlat {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] {w : ℕ} (hw : 2 ≤ w) (hwα : w ≤ Fintype.card α) :
    ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix),
      dominantEigenvalue ρ hρ.isHermitian = (w : ℝ)⁻¹ ∧
      ρ.vonNeumannEntropy = tightLowerFlat (w : ℝ)⁻¹ :=
  let ⟨ρ, hρ, h0, _, he⟩ := flatWitness_spec hw hwα; ⟨ρ, hρ, h0, he⟩

/-- Explicit diagonal density matrix achieving `tightLowerPiecewise w λ₀`. -/
theorem exists_densityMatrix_vonNeumannEntropy_eq_tightLowerPiecewise {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] {w : ℕ} (hw : 2 ≤ w) (hwα : w ≤ Fintype.card α) {lam₀ : ℝ}
    (hlo : (w : ℝ)⁻¹ ≤ lam₀) (hhi : lam₀ ≤ ((w : ℝ) - 1)⁻¹) :
    ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix), dominantEigenvalue ρ hρ.isHermitian = lam₀ ∧
      ρ.vonNeumannEntropy = tightLowerPiecewise w lam₀ := by
  have hw_pos : (0 : ℝ) < w := by positivity
  have hw1 : (0 : ℝ) < (w : ℝ) - 1 := by have : (2 : ℝ) ≤ w := Nat.cast_le.mpr hw; linarith
  obtain ⟨hρ, h0, _, hent⟩ := twoStepDiag_spec (hw.trans hwα)
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (k := w - 1) (m := w) (a := lam₀)
    (b := 1 - ((w : ℝ) - 1) * lam₀) (by omega) (by omega) hw hwα
    ((inv_pos.mpr hw_pos).le.trans hlo)
    (by nlinarith [mul_le_mul_of_nonneg_left hhi hw1.le, mul_inv_cancel₀ hw1.ne'])
    (by nlinarith [mul_le_mul_of_nonneg_left hlo hw_pos.le, mul_inv_cancel₀ hw_pos.ne'])
    (by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring)
  exact ⟨_, hρ, h0, by rw [hent, Nat.cast_sub (by omega), Nat.cast_one,
    tightLowerPiecewise_apply, Real.negMulLog, Real.negMulLog]; ring⟩

/-- Exact piecewise lower bound at `w = 3`, `λ₀ = 2 / 5` (Fig. 1 caption, Sec. 2). -/
theorem tightLowerPiecewise_three_two_fifths_eq : tightLowerPiecewise 3 (2 / 5 : ℝ) =
    -(2 / 5 : ℝ) * Real.log (2 / 5) - (2 / 5 : ℝ) * Real.log (2 / 5) -
      (1 / 5 : ℝ) * Real.log (1 / 5) := by rw [tightLowerPiecewise_apply]; norm_num; ring

/-- Literal Fig. 1 caption formula (Sec. 2) disagrees with `tightLowerPiecewise 3 (2/5)`. -/
theorem tightLowerPiecewise_three_two_fifths_ne : tightLowerPiecewise 3 (2 / 5 : ℝ) ≠
    -(2 / 5 : ℝ) * Real.log (2 / 5) - (2 / 5 : ℝ) * Real.log (2 / 5) -
      (2 / 5 : ℝ) * Real.log (1 / 5) := by
  rw [tightLowerPiecewise_three_two_fifths_eq]; intro h
  have : Real.log (1 / 5 : ℝ) = 0 := by linarith
  linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num)]

/-! ### Section 3: Tight Entropy Upper Bounds (`f₃Exact` and `f₃`) -/

/-- Exact tight upper bound `E(ρ) ≤ f₃Exact(|α|, λ₀)` for `2 ≤ |α|`. -/
theorem vonNeumannEntropy_le_tightUpperExact {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) : ρ.vonNeumannEntropy ≤
      tightUpperExact (Fintype.card α) (dominantEigenvalue ρ hρ.isHermitian) := by
  set m := Fintype.card α; set lam₀ := dominantEigenvalue ρ hρ.isHermitian
  let s := Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hα; linarith
  have hs_c : (s.card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, Nat.cast_sub (by omega),
      Nat.cast_one]
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ ↦ ((m : ℝ) - 1)⁻¹)
    (p := hρ.isHermitian.eigenvalues₀) (fun _ _ ↦ inv_nonneg.mpr hm1.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, hs_c, mul_inv_cancel₀ hm1.ne'])
    (fun i _ ↦ hρ.posSemidef.eigenvalues₀_nonneg i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hbound := mul_le_mul_of_nonneg_left hj hm1.le
  rw [← mul_assoc, mul_inv_cancel₀ hm1.ne', one_mul, show ((m : ℝ) - 1)⁻¹ *
      ∑ i ∈ s, hρ.isHermitian.eigenvalues₀ i = (1 - lam₀) / ((m : ℝ) - 1) by
    rw [sum_erase_zero_eigenvalues₀ hρ, div_eq_inv_mul], Real.negMulLog,
    show ((m : ℝ) - 1) * (-((1 - lam₀) / ((m : ℝ) - 1)) * Real.log ((1 - lam₀) / ((m : ℝ) - 1))) =
      -(1 - lam₀) * Real.log ((1 - lam₀) / ((m : ℝ) - 1)) by field_simp [hm1.ne']] at hbound
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues₀ hρ.isHermitian,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, Fintype.card_pos⟩), ← dominantEigenvalue_def,
    tightUpperExact_apply, Real.negMulLog, neg_mul]; linarith

/-- Exact difference `f₃(α, λ₀) - f₃Exact(α, λ₀)` for `2 ≤ α` and `λ₀ ≤ 1`. -/
theorem tightUpperApprox_sub_tightUpperExact {α : ℕ} (hα : 2 ≤ α) {lam₀ : ℝ} (hle : lam₀ ≤ 1) :
    tightUpperApprox α lam₀ - tightUpperExact α lam₀ =
      (1 - lam₀) * (Real.log (α : ℝ) - Real.log ((α : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp [tightUpperApprox_apply, tightUpperExact_apply]
  have ha1 : (0 : ℝ) < (α : ℝ) - 1 := by have : (2 : ℝ) ≤ α := Nat.cast_le.mpr hα; linarith
  rw [tightUpperApprox_apply, tightUpperExact_apply, Real.log_div (sub_pos.mpr hlt).ne' ha1.ne']
  ring

/-- The asymptotic curve dominates the exact upper bound: `f₃Exact(α, λ₀) ≤ f₃(α, λ₀)`. -/
theorem tightUpperExact_le_tightUpperApprox {α : ℕ} (hα : 2 ≤ α) {lam₀ : ℝ} (hle : lam₀ ≤ 1) :
    tightUpperExact α lam₀ ≤ tightUpperApprox α lam₀ := by
  rw [← sub_nonneg, tightUpperApprox_sub_tightUpperExact hα hle]
  have ha1 : (0 : ℝ) < (α : ℝ) - 1 := by have : (2 : ℝ) ≤ α := Nat.cast_le.mpr hα; linarith
  exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.log_le_log ha1 (by linarith)))

/-- The gap `f₃(α, λ₀) - f₃Exact(α, λ₀)` vanishes as `α → ∞`. -/
theorem tendsto_tightUpperApprox_sub_tightUpperExact {lam₀ : ℝ} (hle : lam₀ ≤ 1) :
    Tendsto (fun α : ℕ ↦ tightUpperApprox α lam₀ - tightUpperExact α lam₀) atTop (𝓝 0) := by
  have hinv : Tendsto (fun α : ℕ ↦ (1 - (α : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
  have hratio : Tendsto (fun α : ℕ ↦ (α : ℝ) / ((α : ℝ) - 1)) atTop (𝓝 1) := by
    refine hinv.congr' ?_; filter_upwards [eventually_ge_atTop 2] with α hα
    have ha1 : (α : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ α := Nat.cast_le.mpr hα; linarith
    field_simp [Nat.cast_ne_zero.mpr (by omega : α ≠ 0), ha1]
  have hlog : Tendsto (fun α : ℕ ↦ (1 - lam₀) * Real.log ((α : ℝ) / ((α : ℝ) - 1)))
      atTop (𝓝 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (1 - lam₀)
  refine hlog.congr' ?_; filter_upwards [eventually_ge_atTop 2] with α hα
  have ha1 : (α : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ α := Nat.cast_le.mpr hα; linarith
  rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) ha1,
    tightUpperApprox_sub_tightUpperExact hα hle]

/-- Explicit diagonal witness achieving `f₃Exact(|α|, λ₀)` for `|α|⁻¹ ≤ λ₀ ≤ 1`. -/
theorem exists_densityMatrix_vonNeumannEntropy_eq_tightUpperExact {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (hα : 2 ≤ Fintype.card α) {lam₀ : ℝ}
    (hlo : (Fintype.card α : ℝ)⁻¹ ≤ lam₀) (hhi : lam₀ ≤ 1) :
    ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix), dominantEigenvalue ρ hρ.isHermitian = lam₀ ∧
      ρ.vonNeumannEntropy = tightUpperExact (Fintype.card α) lam₀ :=
  let ⟨ρ, hρ, h0, _, he⟩ := spikeWitness_spec hα hlo hhi; ⟨ρ, hρ, h0, he⟩

/-! ### Section 4: Semi-Classical Shor Spectra and Curves -/

/-- Pre-SWAP Shor diagonal density matrix on `Fin m` (`(m+1)/(2m)` & `(2m)⁻¹`). -/
def shorPreSwapDensity (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i : Fin m ↦
  ((if i.val = 0 then (m + 1 : ℝ) / (2 * m) else (2 * m : ℝ)⁻¹ : ℝ) : ℂ)
theorem shorPreSwapDensity_def (m : ℕ) : shorPreSwapDensity m = Matrix.diagonal fun i : Fin m ↦
    ((if i.val = 0 then (m + 1 : ℝ) / (2 * m) else (2 * m : ℝ)⁻¹ : ℝ) : ℂ) := by rfl
@[simp] theorem shorPreSwapDensity_apply (m : ℕ) (i j : Fin m) : shorPreSwapDensity m i j =
    if i = j then ((if i.val = 0 then (m + 1 : ℝ) / (2 * m) else (2 * m : ℝ)⁻¹ : ℝ) : ℂ)
    else 0 := by rw [shorPreSwapDensity_def, Matrix.diagonal_apply]
private lemma shorPreSwapDensity_one : shorPreSwapDensity 1 = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [shorPreSwapDensity_apply]

private lemma shorPreSwap_spec {m : ℕ} (hm : 2 ≤ m) :
    let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    ∃ hρ : (shorPreSwapDensity m).IsDensityMatrix,
      dominantEigenvalue (shorPreSwapDensity m) hρ.isHermitian = (m + 1 : ℝ) / (2 * m) ∧
      subdominantEigenvalue (by simpa using hm) (shorPreSwapDensity m) hρ.isHermitian =
        (2 * m : ℝ)⁻¹ ∧ (shorPreSwapDensity m).vonNeumannEntropy =
        Real.negMulLog ((m + 1 : ℝ) / (2 * m)) +
          ((m : ℝ) - 1) * Real.negMulLog ((2 * m : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [shorPreSwapDensity_def]; exact finTwoStepDiag_spec hm (by positivity) (by positivity)
    (by rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity))
    (by field_simp [hm_pos.ne']; ring)

/-- `shorPreSwapDensity m` is a density matrix for `1 ≤ m`. -/
theorem isDensityMatrix_shorPreSwapDensity {m : ℕ} (hm : 1 ≤ m) :
    (shorPreSwapDensity m).IsDensityMatrix := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [shorPreSwapDensity_one]
    exact Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one, by simp⟩
  · exact (shorPreSwap_spec hm2).choose

/-- Dominant eigenvalue of `shorPreSwapDensity m` is `(m + 1) / (2m)` for `1 ≤ m`. -/
theorem dominantEigenvalue_shorPreSwapDensity {m : ℕ} (hm : 1 ≤ m) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    dominantEigenvalue (shorPreSwapDensity m)
      (isDensityMatrix_shorPreSwapDensity hm).isHermitian = (m + 1 : ℝ) / (2 * m) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · dsimp only
    have hsum := sum_eigenvalues₀_eq_one (isDensityMatrix_shorPreSwapDensity (m := 1) le_rfl)
    rw [Finset.sum_eq_single ⟨0, Fintype.card_pos⟩ (fun i _ hi ↦ absurd (Fin.ext (by
      have := Fintype.card_fin 1; omega)) hi) (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum
    rw [dominantEigenvalue_def, hsum]; norm_num
  · exact (shorPreSwap_spec hm2).choose_spec.1

/-- Entropy of `shorPreSwapDensity m` lies on `shorCurve` for `1 ≤ m`. -/
theorem vonNeumannEntropy_shorPreSwapDensity {m : ℕ} (hm : 1 ≤ m) :
    (shorPreSwapDensity m).vonNeumannEntropy = shorCurve ((m + 1 : ℝ) / (2 * m)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [shorPreSwapDensity_one, Matrix.vonNeumannEntropy_one, shorCurve_apply]; norm_num
  · obtain ⟨_, _, _, hent⟩ := shorPreSwap_spec hm2; have hm_pos : (0 : ℝ) < m := by positivity
    rw [hent, shorCurve_apply, Real.negMulLog, Real.negMulLog, neg_mul, neg_mul,
      show 1 - (m + 1 : ℝ) / (2 * m) = ((m : ℝ) - 1) * (2 * m : ℝ)⁻¹ by
        field_simp [hm_pos.ne']; ring,
      show (m + 1 : ℝ) / (2 * m) - 2⁻¹ = (2 * m : ℝ)⁻¹ by field_simp [hm_pos.ne']; ring]; ring

/-- Entanglement gap of `shorPreSwapDensity m` lies on `gapShorCurve` for `2 ≤ m`. -/
theorem entanglementGap_shorPreSwapDensity {m : ℕ} (hm : 2 ≤ m) :
    entanglementGap (by simpa using hm) (shorPreSwapDensity m)
      (isDensityMatrix_shorPreSwapDensity (by omega)).isHermitian =
      gapShorCurve ((m + 1 : ℝ) / (2 * m)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩; have hm_pos : (0 : ℝ) < m := by positivity
  obtain ⟨_, h0, h1, _⟩ := shorPreSwap_spec hm
  have hpos : 0 < 2 * ((m + 1 : ℝ) / (2 * m)) - 1 := by
    rw [show 2 * ((m + 1 : ℝ) / (2 * m)) - 1 = (m : ℝ)⁻¹ by field_simp [hm_pos.ne']; ring]
    exact inv_pos.mpr hm_pos
  rw [entanglementGap_def, h0, h1, gapShorCurve_apply,
    show (2 * m : ℝ)⁻¹ = (2 * ((m + 1 : ℝ) / (2 * m)) - 1) / 2 by field_simp [hm_pos.ne']; ring,
    Real.log_div hpos.ne' (by norm_num)]; ring

/-- Post-SWAP Shor diagonal density matrix on `Fin (2 ^ (m - 1) + 1)`. -/
def shorPostSwapDensity (m : ℕ) : Matrix (Fin (2 ^ (m - 1) + 1)) (Fin (2 ^ (m - 1) + 1)) ℂ :=
  Matrix.diagonal fun i : Fin (2 ^ (m - 1) + 1) ↦
    ((if i.val = 0 then (1 / 2 : ℝ) else ((2 ^ m : ℝ)⁻¹) : ℝ) : ℂ)
theorem shorPostSwapDensity_def (m : ℕ) : shorPostSwapDensity m = Matrix.diagonal fun i ↦
    ((if i.val = 0 then (1 / 2 : ℝ) else ((2 ^ m : ℝ)⁻¹) : ℝ) : ℂ) := by rfl
@[simp] theorem shorPostSwapDensity_apply (m : ℕ) (i j : Fin (2 ^ (m - 1) + 1)) :
    shorPostSwapDensity m i j = if i = j then
      ((if i.val = 0 then (1 / 2 : ℝ) else ((2 ^ m : ℝ)⁻¹) : ℝ) : ℂ) else 0 := by
  rw [shorPostSwapDensity_def, Matrix.diagonal_apply]

private lemma shorPostSwap_spec {m : ℕ} (hm : 1 ≤ m) :
    ∃ hρ : (shorPostSwapDensity m).IsDensityMatrix,
      dominantEigenvalue (shorPostSwapDensity m) hρ.isHermitian = 1 / 2 ∧
      subdominantEigenvalue (by simp [Nat.one_le_two_pow] :
          2 ≤ Fintype.card (Fin (2 ^ (m - 1) + 1)))
        (shorPostSwapDensity m) hρ.isHermitian = (2 ^ m : ℝ)⁻¹ ∧
      (shorPostSwapDensity m).vonNeumannEntropy =
        Real.negMulLog (1 / 2) + (2 ^ (m - 1) : ℝ) * Real.negMulLog ((2 ^ m : ℝ)⁻¹) := by
  have hba : (2 ^ m : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num)
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
  have hpow : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [shorPostSwapDensity_def]
  obtain ⟨hρ, h0, h1, hent⟩ := finTwoStepDiag_spec (n := 2 ^ (m - 1) + 1)
    (Nat.succ_le_succ Nat.one_le_two_pow) (a := 1 / 2) (b := (2 ^ m : ℝ)⁻¹)
    (by norm_num) (by positivity) hba (by simp [hpow]; field_simp; ring)
  exact ⟨hρ, h0, h1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Nat.cast_pow, Nat.cast_ofNat] using hent⟩

/-- `shorPostSwapDensity m` is a density matrix for `1 ≤ m`. -/
theorem isDensityMatrix_shorPostSwapDensity {m : ℕ} (hm : 1 ≤ m) :
    (shorPostSwapDensity m).IsDensityMatrix := (shorPostSwap_spec hm).choose

/-- Dominant eigenvalue of `shorPostSwapDensity m` is `1 / 2` for `1 ≤ m`. -/
theorem dominantEigenvalue_shorPostSwapDensity {m : ℕ} (hm : 1 ≤ m) :
    dominantEigenvalue (shorPostSwapDensity m)
      (isDensityMatrix_shorPostSwapDensity hm).isHermitian = 1 / 2 :=
  (shorPostSwap_spec hm).choose_spec.1

/-- Entropy of `shorPostSwapDensity m` equals `((m + 1) / 2) * ln 2`, spaced by `(1/2) ln 2`. -/
theorem vonNeumannEntropy_shorPostSwapDensity {m : ℕ} (hm : 1 ≤ m) :
    (shorPostSwapDensity m).vonNeumannEntropy = ((m + 1 : ℝ) / 2) * Real.log 2 := by
  obtain ⟨_, _, _, hent⟩ := shorPostSwap_spec hm
  have hpow : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hent, Real.negMulLog, Real.negMulLog, neg_mul, neg_mul, one_div (2 : ℝ), Real.log_inv,
    Real.log_inv, Real.log_pow, show -(2⁻¹ * -Real.log 2) = (1 / 2 : ℝ) * Real.log 2 by ring,
    show (2 : ℝ) ^ (m - 1) * -((2 ^ m : ℝ)⁻¹ * -(↑m * Real.log 2)) =
      ((2 : ℝ) ^ (m - 1) / (2 ^ m : ℝ)) * (↑m * Real.log 2) by ring, hpow,
    show (2 : ℝ) ^ (m - 1) / (2 ^ (m - 1) * 2) = 1 / 2 by field_simp]; ring

/-- Entanglement gap of `shorPostSwapDensity m` equals `(m - 1) * ln 2` (`FIG. Shor_gap`). -/
theorem entanglementGap_shorPostSwapDensity {m : ℕ} (hm : 1 ≤ m) :
    entanglementGap (by simp [Nat.one_le_two_pow] :
        2 ≤ Fintype.card (Fin (2 ^ (m - 1) + 1)))
      (shorPostSwapDensity m) (isDensityMatrix_shorPostSwapDensity hm).isHermitian =
      ((m : ℝ) - 1) * Real.log 2 := by
  obtain ⟨_, h0, h1, _⟩ := shorPostSwap_spec hm
  rw [entanglementGap_def, h0, h1, one_div (2 : ℝ), Real.log_inv, Real.log_inv, Real.log_pow]
  ring

/-- Erratum (`arXiv:2303.13587v5`, Sec. 2.3): literal count `2^m` copies gives trace `3/2 ≠ 1`,
so the literal diagonal matrix is not a density matrix. -/
theorem shor_postSwap_literal_trace_ne_one (m : ℕ) :
    let ρ : Matrix (Fin (2 ^ m + 1)) (Fin (2 ^ m + 1)) ℂ :=
      Matrix.diagonal fun i ↦ ((if i.val = 0 then (1 / 2 : ℝ) else (2 ^ m : ℝ)⁻¹ : ℝ) : ℂ)
    ρ.trace = (3 / 2 : ℂ) ∧ ¬ ρ.IsDensityMatrix := by
  intro ρ
  have htr : ρ.trace = (3 / 2 : ℂ) := by
    have h0 : (0 : Fin (2 ^ m + 1)) ∈ Finset.univ := Finset.mem_univ 0
    have hterm (i : Fin (2 ^ m + 1)) (hi : i ∈ Finset.univ.erase 0) :
        ((if i.val = 0 then (1 / 2 : ℝ) else (2 ^ m : ℝ)⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ m)⁻¹ := by
      have hne : i.val ≠ 0 := fun hz ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hz)
      simp [hne]
    have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin (2 ^ m + 1)),
        ((if i.val = 0 then (1 / 2 : ℝ) else (2 ^ m : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem h0,
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by positivity : (2 : ℂ) ^ m ≠ 0)
    rw [Matrix.trace_diagonal, ← Finset.add_sum_erase Finset.univ _ h0, hsum]
    simp; norm_num
  refine ⟨htr, fun hdm ↦ ?_⟩
  have h1 := htr.symm.trans hdm.trace
  norm_num at h1

/-! ### Section 5: Entanglement Gap Tight Bounds (`g₁`, `g₂`, `g₃Exact`, `g₃`) -/

private lemma sum_erase_two_eigenvalues₀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    dominantEigenvalue ρ hρ.isHermitian + subdominantEigenvalue hα ρ hρ.isHermitian +
      ∑ k ∈ (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card α))).erase
        ⟨1, by omega⟩, hρ.isHermitian.eigenvalues₀ k = 1 := by
  have hi01 : (⟨1, by omega⟩ : Fin (Fintype.card α)) ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩ :=
    Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp), Finset.mem_univ _⟩
  rw [dominantEigenvalue_def, subdominantEigenvalue_def, ← sum_eigenvalues₀_eq_one hρ,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ _), ← Finset.add_sum_erase _ _ hi01]; ring

/-- If `λ₀ < 1` on `2 ≤ |α|`, then the subdominant eigenvalue `λ₁` is strictly positive. -/
theorem subdominantEigenvalue_pos_of_dominantEigenvalue_lt_one {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (hα : 2 ≤ Fintype.card α) {ρ : Matrix α α ℂ}
    (hρ : ρ.IsDensityMatrix) (hlt : dominantEigenvalue ρ hρ.isHermitian < 1) :
    0 < subdominantEigenvalue hα ρ hρ.isHermitian := by
  refine lt_of_le_of_ne (subdominantEigenvalue_nonneg hα hρ.posSemidef) fun h0 ↦ ?_
  have hrem : ∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩, hρ.isHermitian.eigenvalues₀ i ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ (hρ.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr
      (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)))))
      |>.trans ((subdominantEigenvalue_def hα _ _).symm.trans h0.symm).le
  linarith [sum_erase_zero_eigenvalues₀ hρ]

/-- Flat lower bound `0 = g₂ ≤ δξ` whenever `0 < λ₁`. -/
theorem gapLowerFlat_le_entanglementGap {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    (hlam₁ : 0 < subdominantEigenvalue hα ρ hρ.isHermitian) :
    gapLowerFlat ≤ entanglementGap hα ρ hρ.isHermitian := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [gapLowerFlat_eq_zero, entanglementGap_def, sub_nonneg]
  exact Real.log_le_log hlam₁ (subdominantEigenvalue_le_dominantEigenvalue hα hρ.isHermitian)

/-- Binary lower bound `g₁(λ₀) ≤ δξ` for `0 < λ₁` (which implies `λ₀ < 1`). -/
theorem gapLowerBinary_le_entanglementGap {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    (hlam₁ : 0 < subdominantEigenvalue hα ρ hρ.isHermitian) :
    gapLowerBinary (dominantEigenvalue ρ hρ.isHermitian) ≤
      entanglementGap hα ρ hρ.isHermitian := by
  have hnn : 0 ≤ ∑ k ∈ (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card α))).erase
      ⟨1, by omega⟩, hρ.isHermitian.eigenvalues₀ k :=
    Finset.sum_nonneg fun k _ ↦ hρ.posSemidef.eigenvalues₀_nonneg k
  rw [gapLowerBinary_apply, entanglementGap_def]
  exact sub_le_sub_left (Real.log_le_log hlam₁ (by linarith [sum_erase_two_eigenvalues₀ hα hρ])) _

/-- Equality `δξ = g₁(λ₀)` holds if and only if `rank(ρ) = 2`. -/
theorem entanglementGap_eq_gapLowerBinary_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    (hlam₁ : 0 < subdominantEigenvalue hα ρ hρ.isHermitian)
    (hlt : dominantEigenvalue ρ hρ.isHermitian < 1) : entanglementGap hα ρ hρ.isHermitian =
      gapLowerBinary (dominantEigenvalue ρ hρ.isHermitian) ↔ ρ.rank = 2 := by
  have hsum := sum_erase_two_eigenvalues₀ hα hρ
  have h2rk : 2 ≤ ρ.rank := by_contra fun h ↦ hlam₁.ne' ((subdominantEigenvalue_def hα _ _).trans
    ((hρ.posSemidef.rank_le_iff_eigenvalues₀_eq_zero 1).mp (by omega) ⟨1, by omega⟩ le_rfl))
  rw [entanglementGap_def, gapLowerBinary_apply, sub_right_inj,
    Real.log_injOn_pos.eq_iff hlam₁ (sub_pos.mpr hlt),
    show subdominantEigenvalue hα ρ hρ.isHermitian = 1 - dominantEigenvalue ρ hρ.isHermitian ↔
      ∑ k ∈ (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card α))).erase
        ⟨1, by omega⟩, hρ.isHermitian.eigenvalues₀ k = 0 from ⟨fun h ↦ by linarith, fun h ↦ by
      linarith⟩,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hρ.posSemidef.eigenvalues₀_nonneg k]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun h ↦ le_antisymm ((hρ.posSemidef.rank_le_iff_eigenvalues₀_eq_zero 2).mpr
    fun k hk ↦ h k ⟨fun h0 ↦ by have hv := congr_arg Fin.val h0; dsimp at hv; omega,
      fun h1 ↦ by have hv := congr_arg Fin.val h1; dsimp at hv; omega⟩) h2rk,
    fun h k hk ↦ (hρ.posSemidef.rank_le_iff_eigenvalues₀_eq_zero 2).mp h.le k
      (by have := Fin.val_ne_of_ne hk.1; have := Fin.val_ne_of_ne hk.2; dsimp at *; omega)⟩

/-- Exact tight upper bound `δξ ≤ g₃Exact(|α|, λ₀)` for `2 ≤ |α|` and `λ₀ < 1`. -/
theorem entanglementGap_le_gapUpperExact {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hα : 2 ≤ Fintype.card α) {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix)
    (hlt : dominantEigenvalue ρ hρ.isHermitian < 1) : entanglementGap hα ρ hρ.isHermitian ≤
      gapUpperExact (Fintype.card α) (dominantEigenvalue ρ hρ.isHermitian) := by
  have hm1 : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card α := Nat.cast_le.mpr hα; linarith
  have hs_c : ((Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card α))).card : ℝ) =
      (Fintype.card α : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]
  have hle_mul : 1 - dominantEigenvalue ρ hρ.isHermitian ≤
      ((Fintype.card α : ℝ) - 1) * subdominantEigenvalue hα ρ hρ.isHermitian := by
    rw [← sum_erase_zero_eigenvalues₀ hρ, ← hs_c, ← nsmul_eq_mul, ← Finset.sum_const,
      subdominantEigenvalue_def]
    exact Finset.sum_le_sum fun i hi ↦ hρ.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr
      (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h))))
  rw [entanglementGap_def, gapUpperExact_apply]
  exact sub_le_sub_left (Real.log_le_log (div_pos (sub_pos.mpr hlt) hm1)
    ((div_le_iff₀ hm1).mpr (hle_mul.trans_eq (mul_comm _ _)))) _

/-- Asymptotic gap upper bound dominates exact gap upper bound: `g₃Exact(α, λ₀) ≤ g₃(α, λ₀)`. -/
theorem gapUpperExact_le_gapUpperApprox {α : ℕ} (hα : 2 ≤ α) {lam₀ : ℝ} (hlt : lam₀ < 1) :
    gapUpperExact α lam₀ ≤ gapUpperApprox α lam₀ := by
  have h1l : 0 < 1 - lam₀ := sub_pos.mpr hlt
  have ha1 : (0 : ℝ) < (α : ℝ) - 1 := by have : (2 : ℝ) ≤ α := Nat.cast_le.mpr hα; linarith
  rw [gapUpperExact_apply, gapUpperApprox_apply]
  exact sub_le_sub_left (Real.log_le_log (div_pos h1l (by positivity))
    (div_le_div_of_nonneg_left h1l.le ha1 (by linarith))) _

/-- Tightness witness for `g₁`: rank-2 diagonal density matrix achieving `gapLowerBinary λ₀`. -/
theorem exists_densityMatrix_entanglementGap_eq_gapLowerBinary {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (hα : 2 ≤ Fintype.card α) {lam₀ : ℝ} (hlo : 1 / 2 ≤ lam₀)
    (hlt : lam₀ < 1) : ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix),
      dominantEigenvalue ρ hρ.isHermitian = lam₀ ∧
      entanglementGap hα ρ hρ.isHermitian = gapLowerBinary lam₀ :=
  let ⟨ρ, hρ, h0, h1, _⟩ := binaryWitness_spec hα hlo hlt.le
  ⟨ρ, hρ, h0, by rw [entanglementGap_def, h0, h1, gapLowerBinary_apply]⟩

/-- Tightness witness for `g₂ = 0`: uniform rank-`w` diagonal density matrix. -/
theorem exists_densityMatrix_entanglementGap_eq_gapLowerFlat {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (hα : 2 ≤ Fintype.card α) {w : ℕ} (hw : 2 ≤ w)
    (hwα : w ≤ Fintype.card α) : ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix),
      dominantEigenvalue ρ hρ.isHermitian = (w : ℝ)⁻¹ ∧
      entanglementGap hα ρ hρ.isHermitian = gapLowerFlat :=
  let ⟨ρ, hρ, h0, h1, _⟩ := flatWitness_spec hw hwα
  ⟨ρ, hρ, h0, by rw [entanglementGap_def, h0, h1, sub_self, gapLowerFlat_eq_zero]⟩

/-- Tightness witness for `g₃Exact`: diagonal matrix achieving `gapUpperExact |α| λ₀`. -/
theorem exists_densityMatrix_entanglementGap_eq_gapUpperExact {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (hα : 2 ≤ Fintype.card α) {lam₀ : ℝ}
    (hlo : (Fintype.card α : ℝ)⁻¹ ≤ lam₀) (hlt : lam₀ < 1) :
    ∃ (ρ : Matrix α α ℂ) (hρ : ρ.IsDensityMatrix), dominantEigenvalue ρ hρ.isHermitian = lam₀ ∧
      entanglementGap hα ρ hρ.isHermitian = gapUpperExact (Fintype.card α) lam₀ :=
  let ⟨ρ, hρ, h0, h1, _⟩ := spikeWitness_spec hα hlo hlt.le
  ⟨ρ, hρ, h0, by rw [entanglementGap_def, h0, h1, gapUpperExact_apply]⟩

/-! ### Section 6: Rényi Entropy Limits, Monotonicity, Continuity, and Differentiability -/

/-- Collision entropy (`d = 2`) equals `-ln Re(Tr(ρ²))` for any positive semidefinite `ρ`. -/
theorem matrixRenyiEntropy_two_eq {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) :
    matrixRenyiEntropy 2 ρ hρ.isHermitian = -Real.log (RCLike.re (ρ ^ 2).trace) := by
  rw [matrixRenyiEntropy_of_ne (by norm_num) (by norm_num),
    hρ.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2, map_sum,
    show (1 - (2 : ℝ))⁻¹ = -1 by norm_num, neg_one_mul]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-- Matrix Rényi entropy `E_d(ρ)` is antitone in `d ∈ (0, ∞)` for any density matrix `ρ`. -/
theorem matrixRenyiEntropy_antitone {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.IsDensityMatrix) :
    AntitoneOn (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian) (Set.Ioi 0) := by
  have heq (d : ℝ) (hd : 0 < d) : matrixRenyiEntropy d ρ hρ.isHermitian =
      (InformationTheory.pmfRenyiEntropy (ENNReal.ofReal d)
        (spectralPMF ρ hρ.posSemidef hρ.trace)).toReal :=
    if hd1 : d = 1 then by
      simpa [hd1] using matrixRenyiEntropy_one_eq_toReal_pmfShannonEntropy hρ.posSemidef hρ.trace
    else matrixRenyiEntropy_eq_pmfRenyiEntropy hd hd1 hρ.posSemidef hρ.trace
  intro d₁ hd₁ d₂ hd₂ hle; dsimp only; rw [heq d₁ hd₁, heq d₂ hd₂]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (InformationTheory.pmfRenyiEntropy_le_log_card _ _))
    (InformationTheory.pmfRenyiEntropy_anti _ (ENNReal.ofReal_le_ofReal hle))

private def posEigs {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.IsHermitian) : Finset α := Finset.univ.filter fun i ↦ 0 < hρ.eigenvalues i
private lemma card_posEigs {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) : (posEigs hρ.isHermitian).card = ρ.rank := by
  rw [hρ.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  exact congr_arg Finset.card (Finset.ext fun i ↦ by
    simp [posEigs, lt_iff_le_and_ne, hρ.eigenvalues_nonneg i, eq_comm])
private lemma posEigs_nonempty {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.IsDensityMatrix) : (posEigs hρ.isHermitian).Nonempty := by
  by_contra h0
  have he : ∀ i : α, hρ.isHermitian.eigenvalues i ≤ 0 := fun i ↦ by
    by_contra! hp
    exact h0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩⟩
  have hsum_le : ∑ i : α, hρ.isHermitian.eigenvalues i ≤ 0 := Finset.sum_nonpos fun i _ ↦ he i
  linarith [sum_eigenvalues_eq_one hρ, hsum_le]
private lemma sum_eigenvalues_rpow_eq_posEigs {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) {d : ℝ} (hd0 : d ≠ 0) :
    ∑ i : α, (hρ.isHermitian.eigenvalues i) ^ d =
      ∑ i ∈ posEigs hρ.isHermitian, (hρ.isHermitian.eigenvalues i) ^ d :=
  (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
    rw [le_antisymm (by simpa [posEigs] using hi) (hρ.eigenvalues_nonneg i),
      Real.zero_rpow hd0]).symm
private lemma hasDerivAt_sum_posEigs_rpow {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (d₀ : ℝ) :
    HasDerivAt (fun d : ℝ ↦ ∑ i ∈ posEigs hρ.isHermitian, (hρ.isHermitian.eigenvalues i) ^ d)
      (∑ i ∈ posEigs hρ.isHermitian,
        (hρ.isHermitian.eigenvalues i) ^ d₀ * Real.log (hρ.isHermitian.eigenvalues i)) d₀ :=
  HasDerivAt.fun_sum fun _ hi ↦
    (Real.hasStrictDerivAt_const_rpow (Finset.mem_filter.mp hi).2 d₀).hasDerivAt

/-- Right-hand limit `lim_{d → 0⁺} E_d(ρ) = ln rank(ρ)` for any density matrix `ρ`. -/
theorem matrixRenyiEntropy_tendsto_zero_right {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian) (𝓝[>] 0) (𝓝 (Real.log ρ.rank)) := by
  have hrk : (0 : ℝ) < ρ.rank :=
    card_posEigs hρ.posSemidef ▸ Nat.cast_pos.mpr (posEigs_nonempty hρ).card_pos
  have hZ : Tendsto (fun d : ℝ ↦ ∑ i ∈ posEigs hρ.isHermitian, (hρ.isHermitian.eigenvalues i) ^ d)
      (𝓝 0) (𝓝 (ρ.rank : ℝ)) := by simpa [card_posEigs hρ.posSemidef] using
    (hasDerivAt_sum_posEigs_rpow hρ.posSemidef 0).continuousAt.tendsto
  refine Tendsto.congr' ?_ (show Tendsto _ (𝓝[>] 0) (𝓝 (Real.log ρ.rank)) by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).inv₀ (by norm_num)).mul
      ((Real.continuousAt_log hrk.ne').tendsto.comp hZ)).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with d hd
  rw [matrixRenyiEntropy_of_ne hd.1.ne' hd.2.ne,
    sum_eigenvalues_rpow_eq_posEigs hρ.posSemidef hd.1.ne']

/-- Rank-1 counterexample (`Fin 2`, L749): `lim_{d → 0⁺} E_d(ρ) = 0 ≠ ln 2 = E_0(ρ)`. -/
theorem exists_densityMatrix_renyi_zero_discontinuous :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.IsDensityMatrix),
      Tendsto (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian) (𝓝[>] 0) (𝓝 0) ∧
      matrixRenyiEntropy 0 ρ hρ.isHermitian = Real.log 2 ∧ (0 : ℝ) ≠ Real.log 2 := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      by simp [ρ, Matrix.trace_diagonal]⟩
  have hrk : ρ.rank = 1 := by simp [ρ, Matrix.rank_diagonal]
  exact ⟨ρ, hρ, by simpa [hrk] using matrixRenyiEntropy_tendsto_zero_right hρ,
    by simp [matrixRenyiEntropy_zero], (Real.log_pos (by norm_num)).ne⟩

/-- Limit at `d = 1`: `lim_{d → 1} E_d(ρ) = E(ρ)` (von Neumann entropy). -/
theorem matrixRenyiEntropy_tendsto_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian) (𝓝[≠] 1) (𝓝 ρ.vonNeumannEntropy) := by
  let Z : ℝ → ℝ := fun d ↦ ∑ i ∈ posEigs hρ.isHermitian, (hρ.isHermitian.eigenvalues i) ^ d
  have hZ1 : Z 1 = 1 := by simpa [Z, sum_eigenvalues_eq_one hρ] using
    (sum_eigenvalues_rpow_eq_posEigs hρ.posSemidef (d := 1) one_ne_zero).symm
  have hsum1 : ∑ i ∈ posEigs hρ.isHermitian, hρ.isHermitian.eigenvalues i = 1 := by
    simpa [Z] using hZ1
  have hderiv_log : HasDerivAt (fun d ↦ Real.log (Z d)) (∑ i ∈ posEigs hρ.isHermitian,
      hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i)) 1 := by
    simpa [Z, hsum1] using (hasDerivAt_sum_posEigs_rpow hρ.posSemidef 1).log
      (by change Z 1 ≠ 0; rw [hZ1]; exact one_ne_zero)
  have hvn : -(∑ i ∈ posEigs hρ.isHermitian, hρ.isHermitian.eigenvalues i *
      Real.log (hρ.isHermitian.eigenvalues i)) = ρ.vonNeumannEntropy := by
    rw [← Finset.sum_neg_distrib, hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]
    simp_rw [Real.negMulLog_eq_neg]; exact Finset.sum_subset (Finset.filter_subset _ _)
      fun i _ hi ↦ by simp [le_antisymm (by simpa [posEigs] using hi)
        (hρ.posSemidef.eigenvalues_nonneg i)]
  have hlim := hderiv_log.tendsto_slope.neg; rw [hvn] at hlim; refine hlim.congr' ?_
  filter_upwards [Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one))
    self_mem_nhdsWithin] with d hd
  rw [slope_def_field, hZ1, Real.log_one, sub_zero, matrixRenyiEntropy_of_ne hd.1.ne' hd.2,
    sum_eigenvalues_rpow_eq_posEigs hρ.posSemidef hd.1.ne',
    show (1 - d)⁻¹ = -(d - 1)⁻¹ by rw [← inv_neg]; ring_nf]; dsimp only [Z]; ring

/-- Limit as `d → ∞`: `lim_{d → ∞} E_d(ρ) = -ln λ₀` (min-entropy). -/
theorem matrixRenyiEntropy_tendsto_atTop {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian) atTop
      (𝓝 (-Real.log (dominantEigenvalue ρ hρ.isHermitian))) := by
  set lam₀ := dominantEigenvalue ρ hρ.isHermitian
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hlam₀ : 0 < lam₀ := (inv_pos.mpr hcard).trans_le (inv_card_le_dominantEigenvalue hρ)
  let i₀ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))) ⟨0, Fintype.card_pos⟩
  have hi₀ : hρ.isHermitian.eigenvalues i₀ = lam₀ :=
    (hρ.isHermitian.eigenvalues_apply_equivOfCardEq _).trans (dominantEigenvalue_def _ _).symm
  have hinv1 : Tendsto (fun d : ℝ ↦ (d - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hratio : Tendsto (fun d : ℝ ↦ d / (d - 1)) atTop (𝓝 1) :=
    (show Tendsto (fun d : ℝ ↦ 1 + (d - 1)⁻¹) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv1).congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with d hd
      field_simp [(sub_pos.mpr hd).ne']; ring)
  have hb : ∀ᶠ d in atTop, -(Real.log (Fintype.card α) * (d - 1)⁻¹) -
      (d / (d - 1)) * Real.log lam₀ ≤ matrixRenyiEntropy d ρ hρ.isHermitian ∧
      matrixRenyiEntropy d ρ hρ.isHermitian ≤ -((d / (d - 1)) * Real.log lam₀) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with d hd
    have hlo_p : lam₀ ^ d ≤ ∑ i : α, (hρ.isHermitian.eigenvalues i) ^ d := hi₀ ▸
      Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hρ.posSemidef.eigenvalues_nonneg i) d)
        (Finset.mem_univ i₀)
    have hhi_p : ∑ i : α, (hρ.isHermitian.eigenvalues i) ^ d ≤ (Fintype.card α : ℝ) * lam₀ ^ d :=
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hρ.posSemidef.eigenvalues_nonneg i)
        (eigenvalues_le_dominantEigenvalue hρ.isHermitian i) (zero_le_one.trans hd.le)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hd1 : 0 ≤ (d - 1)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hd).le
    have hpow : 0 < lam₀ ^ d := Real.rpow_pos_of_pos hlam₀ d
    rw [matrixRenyiEntropy_of_ne (zero_lt_one.trans hd).ne' hd.ne',
      show (1 - d)⁻¹ = -(d - 1)⁻¹ by rw [← inv_neg]; ring_nf, neg_mul]
    exact ⟨(neg_le_neg (mul_le_mul_of_nonneg_left ((Real.log_le_log (hpow.trans_le hlo_p)
      hhi_p).trans_eq (by rw [Real.log_mul hcard.ne' hpow.ne', Real.log_rpow hlam₀]))
      hd1)).trans_eq' (by ring), neg_le_neg ((mul_le_mul_of_nonneg_left
      ((Real.log_rpow hlam₀ d).symm.trans_le (Real.log_le_log hpow hlo_p)) hd1).trans_eq'
      (by ring))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using
    (hinv1.const_mul (Real.log (Fintype.card α))).neg.sub (hratio.mul_const (Real.log lam₀)))
    (by simpa using (hratio.mul_const (Real.log lam₀)).neg) (hb.mono fun _ h ↦ h.1)
    (hb.mono fun _ h ↦ h.2)

/-- For any density matrix `ρ`, `d ↦ E_d(ρ)` is differentiable on `(0, ∞) \ {1}`. -/
theorem differentiableOn_matrixRenyiEntropy {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    DifferentiableOn ℝ (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian) (Set.Ioi 0 \ {1}) := by
  intro d₀ hd₀
  have heq : (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian) =ᶠ[𝓝 d₀] (fun d ↦ (1 - d)⁻¹ *
      Real.log (∑ i ∈ posEigs hρ.isHermitian, (hρ.isHermitian.eigenvalues i) ^ d)) := by
    filter_upwards [(isOpen_Ioi.sdiff isClosed_singleton).mem_nhds hd₀] with d hd
    rw [matrixRenyiEntropy_of_ne hd.1.ne' hd.2,
      sum_eigenvalues_rpow_eq_posEigs hρ.posSemidef hd.1.ne']
  have hZ_pos : 0 < ∑ i ∈ posEigs hρ.isHermitian, (hρ.isHermitian.eigenvalues i) ^ d₀ :=
    let ⟨i₀, hi₀⟩ := posEigs_nonempty hρ
    (Real.rpow_pos_of_pos (Finset.mem_filter.mp hi₀).2 d₀).trans_le (Finset.single_le_sum
      (fun i hi ↦ Real.rpow_nonneg (Finset.mem_filter.mp hi).2.le d₀) hi₀)
  exact DifferentiableAt.differentiableWithinAt (((((differentiableAt_const (1 : ℝ)).sub
    differentiableAt_id).inv (sub_ne_zero.mpr (Ne.symm (by simpa using hd₀.2)))).mul
    ((hasDerivAt_sum_posEigs_rpow hρ.posSemidef d₀).differentiableAt.log
      hZ_pos.ne')).congr_of_eventuallyEq heq)

/-- For any density matrix `ρ`, `d ↦ E_d(ρ)` is continuous on `(0, ∞)`. -/
theorem continuousOn_matrixRenyiEntropy {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    ContinuousOn (fun d ↦ matrixRenyiEntropy d ρ hρ.isHermitian) (Set.Ioi 0) := by
  intro d₀ hd₀; by_cases hd₁ : d₀ = 1
  · subst hd₁
    exact (continuousWithinAt_compl_self.mp (by simpa [ContinuousWithinAt,
      matrixRenyiEntropy_one] using matrixRenyiEntropy_tendsto_one hρ)).continuousWithinAt
  · exact ((differentiableOn_matrixRenyiEntropy hρ).continuousOn.continuousAt
      ((isOpen_Ioi.sdiff isClosed_singleton).mem_nhds ⟨hd₀, hd₁⟩)).continuousWithinAt

end Papers.arxiv_2303_13587
