module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Roy, Sudhan Majhi, "Direct
   Constructions of Multiple Shift Complementary Sets of Flexible Lengths", arXiv:2305.04698
   (v2), https://arxiv.org/abs/2305.04698. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementarySeq.Pmepr
public import Papers.arxiv_2305_04698.MultiPrimeMscs

/-!
# PMEPR Upper Bounds for Multiple Shift Complementary Sets

Formalization of Section III-B (`Bound for PMEPR`) of `arXiv:2305.04698v2` ("Direct
Constructions of Multiple Shift Complementary Sets of Flexible Lengths" by Abhishek Roy and
Sudhan Majhi):

1. **General MSCS PMEPR upper bounds**: formalizes the two-sequence MSCS PMEPR bound
   (`Papers.arxiv_2305_04698.lemma_xin_pmepr` and `Papers.arxiv_2305_04698.setPmepr_lemma_xin`)
   and the normalized general $(M, L, S)$-MSCS PMEPR upper bound under either entrywise unit
   modulus (`Papers.arxiv_2305_04698.lemma_PMEPR`,
   `Papers.arxiv_2305_04698.setPmepr_lemma_PMEPR`) or total $\ell^2$ energy normalization
   (`Papers.arxiv_2305_04698.lemma_PMEPR_of_energy_le`,
   `Papers.arxiv_2305_04698.setPmepr_lemma_PMEPR_of_energy_le`).
2. **Unimodularity and PMEPR bounds for the single-prime construction**: proves entrywise unit
   modulus (`Papers.arxiv_2305_04698.norm_singlePrimePhaseSeq`) and the $p^s$ PMEPR upper bound
   (`Papers.arxiv_2305_04698.pmepr_thm_main` and `Papers.arxiv_2305_04698.setPmepr_thm_main`)
   for `Papers.arxiv_2305_04698.singlePrimePhaseSeq`.
3. **Unimodularity and PMEPR bounds for the multi-prime and GCS constructions**: proves entrywise
   unit modulus (`Papers.arxiv_2305_04698.norm_multiPrimePhaseSeq`) and the
   $\prod_{\alpha=1}^k p_\alpha^{s_\alpha}$ PMEPR upper bound
   (`Papers.arxiv_2305_04698.pmepr_thm_gen`, `Papers.arxiv_2305_04698.setPmepr_thm_gen`,
   `Papers.arxiv_2305_04698.pmepr_thm_gen_pairwise_ne`,
   `Papers.arxiv_2305_04698.setPmepr_thm_gen_pairwise_ne`), together with the
   $\prod_{\alpha=1}^k p_\alpha$ Golay complementary set bound when $s_\alpha = 1$
   (`Papers.arxiv_2305_04698.pmepr_remark_1`, `Papers.arxiv_2305_04698.setPmepr_remark_1`).
4. **Unimodularity and PMEPR bounds for the extended multi-prime construction**: proves entrywise
   unit modulus (`Papers.arxiv_2305_04698.norm_extendedMultiPrimePhaseSeq`) and the
   $p_{\mathrm{ext}} \prod_{\alpha=1}^k p_\alpha$ PMEPR upper bound
   (`Papers.arxiv_2305_04698.pmepr_thm_gen_2`, `Papers.arxiv_2305_04698.setPmepr_thm_gen_2`,
   `Papers.arxiv_2305_04698.pmepr_thm_gen_2_of_pairwise_ne`,
   `Papers.arxiv_2305_04698.setPmepr_thm_gen_2_of_pairwise_ne`).

## Main declarations

* `Papers.arxiv_2305_04698.lemma_xin_pmepr`,
  `Papers.arxiv_2305_04698.setPmepr_lemma_xin`,
  `Papers.arxiv_2305_04698.lemma_PMEPR`,
  `Papers.arxiv_2305_04698.lemma_PMEPR_of_energy_le`,
  `Papers.arxiv_2305_04698.setPmepr_lemma_PMEPR`,
  `Papers.arxiv_2305_04698.setPmepr_lemma_PMEPR_of_energy_le`: universal PMEPR upper bounds
  for $(2, L, S)$-MSCSs and normalized $(M, L, S)$-MSCSs.
* `Papers.arxiv_2305_04698.norm_singlePrimePhaseSeq`,
  `Papers.arxiv_2305_04698.pmepr_thm_main`,
  `Papers.arxiv_2305_04698.setPmepr_thm_main`: unimodularity and $p^s$ PMEPR bounds for
  `Papers.arxiv_2305_04698.singlePrimePhaseSeq`.
* `Papers.arxiv_2305_04698.norm_multiPrimePhaseSeq`,
  `Papers.arxiv_2305_04698.pmepr_thm_gen`,
  `Papers.arxiv_2305_04698.setPmepr_thm_gen`,
  `Papers.arxiv_2305_04698.pmepr_thm_gen_pairwise_ne`,
  `Papers.arxiv_2305_04698.setPmepr_thm_gen_pairwise_ne`,
  `Papers.arxiv_2305_04698.pmepr_remark_1`,
  `Papers.arxiv_2305_04698.setPmepr_remark_1`: unimodularity and PMEPR bounds for
  `Papers.arxiv_2305_04698.multiPrimePhaseSeq`.
* `Papers.arxiv_2305_04698.norm_extendedMultiPrimePhaseSeq`,
  `Papers.arxiv_2305_04698.pmepr_thm_gen_2`,
  `Papers.arxiv_2305_04698.setPmepr_thm_gen_2`,
  `Papers.arxiv_2305_04698.pmepr_thm_gen_2_of_pairwise_ne`,
  `Papers.arxiv_2305_04698.setPmepr_thm_gen_2_of_pairwise_ne`: unimodularity and PMEPR bounds for
  `Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq`.

## Source correspondence

Corresponds to `Abhishek_MSCS_v7.tex` (Section III-B):
* Lemma 1 (two-sequence MSCS PMEPR bound; Xin and Fair 2004, `Abhishek_MSCS_v7.tex:604-606`):
  `Papers.arxiv_2305_04698.lemma_xin_pmepr` and `Papers.arxiv_2305_04698.setPmepr_lemma_xin`.
* Lemma 2 (`Abhishek_MSCS_v7.tex:608-610`, with explicit unit-modulus or total-energy
  normalization): `Papers.arxiv_2305_04698.lemma_PMEPR`,
  `Papers.arxiv_2305_04698.lemma_PMEPR_of_energy_le`,
  `Papers.arxiv_2305_04698.setPmepr_lemma_PMEPR`, and
  `Papers.arxiv_2305_04698.setPmepr_lemma_PMEPR_of_energy_le`.
* PMEPR bounds applied to Theorem 1 (`Abhishek_MSCS_v7.tex:336-347`), Theorem 2
  (`Abhishek_MSCS_v7.tex:447-464`), Remark 2 (`Abhishek_MSCS_v7.tex:560-562`), and Theorem 3
  (`Abhishek_MSCS_v7.tex:566-568`): `Papers.arxiv_2305_04698.pmepr_thm_main`,
  `Papers.arxiv_2305_04698.setPmepr_thm_main`, `Papers.arxiv_2305_04698.pmepr_thm_gen`,
  `Papers.arxiv_2305_04698.setPmepr_thm_gen`,
  `Papers.arxiv_2305_04698.pmepr_thm_gen_pairwise_ne`,
  `Papers.arxiv_2305_04698.setPmepr_thm_gen_pairwise_ne`,
  `Papers.arxiv_2305_04698.pmepr_remark_1`, `Papers.arxiv_2305_04698.setPmepr_remark_1`,
  `Papers.arxiv_2305_04698.pmepr_thm_gen_2`, `Papers.arxiv_2305_04698.setPmepr_thm_gen_2`,
  `Papers.arxiv_2305_04698.pmepr_thm_gen_2_of_pairwise_ne`, and
  `Papers.arxiv_2305_04698.setPmepr_thm_gen_2_of_pairwise_ne`.

## Formalization Notes

* Section III-A (`Abhishek_MSCS_v7.tex:585-593`) introduces PMEPR with denominator $L$ for
  $\mathbb{Z}_\lambda$-valued phase sequences (whose $\omega_\lambda$-phase codes are unimodular).
  Because Definition 3 (`Abhishek_MSCS_v7.tex:223-229`) permits arbitrary complex MSCSs,
  `Papers.arxiv_2305_04698.lemma_PMEPR` and `Papers.arxiv_2305_04698.lemma_PMEPR_of_energy_le`
  make the implicit entrywise unit-modulus (`‖A i j‖ = 1`) or total $\ell^2$-energy
  (`∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ M * L`) normalization explicit (see
  `Papers.arxiv_2305_04698.not_pmepr_le_pmeprCounterFamily` in
  `Papers/arxiv_2305_04698/ErrataCounterexamples.lean` for an unnormalized counterexample).
* All phase-coded constructions in `arXiv:2305.04698v2` are unimodular, so their PMEPR bounds
  hold unconditionally. See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_04698

open PaperLib.InformationTheory

/-! ### Private Coercion Helpers -/

section PrivateHelpers

private lemma cast_mul_pow_sub_one {p s : ℕ} (hs₁ : 1 ≤ s) :
    (p : ℝ) * ((p ^ (s - 1) : ℕ) : ℝ) = (p ^ s : ℝ) := by
  rw [← Nat.cast_mul, ← pow_succ', Nat.sub_add_cancel hs₁, Nat.cast_pow]

private lemma cast_prod_mul_prod_pow_sub_one {k : ℕ} (p s : Fin k → ℕ)
    (hs₁ : ∀ α, 1 ≤ s α) :
    ((∏ α : Fin k, p α : ℕ) : ℝ) * ((∏ α : Fin k, p α ^ (s α - 1) : ℕ) : ℝ) =
      (∏ α : Fin k, p α ^ s α : ℝ) := by
  rw [← Nat.cast_mul, ← Finset.prod_mul_distrib, Nat.cast_prod]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [← pow_succ', Nat.sub_add_cancel (hs₁ α), Nat.cast_pow]

private lemma cast_prod_mul_ext {k : ℕ} (p : Fin k → ℕ) (p_ext : ℕ) :
    ((∏ α : Fin k, p α : ℕ) : ℝ) * (p_ext : ℝ) = (p_ext * ∏ α : Fin k, p α : ℝ) := by
  rw [Nat.cast_prod, mul_comm]

private lemma cast_prod_castSucc_mul_last {k : ℕ} (p : Fin (k + 1) → ℕ) :
    ((∏ α : Fin k, p α.castSucc : ℕ) : ℝ) * (p ⟨k, Nat.lt_succ_self k⟩ : ℝ) =
      (∏ α : Fin (k + 1), p α : ℝ) := by
  rw [Fin.prod_univ_castSucc (fun α : Fin (k + 1) ↦ (p α : ℝ)), Nat.cast_prod]
  rfl

end PrivateHelpers

/-! ### General MSCS PMEPR Upper Bounds -/

section GeneralMscsPmepr

/-- Two-sequence MSCS PMEPR upper bound: every constituent sequence of a unimodular `(2, L, S)`-MSCS
with `0 < L` satisfies
`PaperLib.InformationTheory.ComplementarySeq.pmepr (A i) f df ≤ (2 * S : ℝ)`. -/
theorem lemma_xin_pmepr {L S : ℕ} (hL : 0 < L)
    {A : Fin 2 → Fin L → ℂ} (hA : ComplementarySeq.IsMultipleShiftComplementarySet 2 L S A)
    (hca : ∀ i : Fin 2, ∀ j : Fin L, ‖A i j‖ = 1) (f df : ℝ) (i : Fin 2) :
    ComplementarySeq.pmepr (A i) f df ≤ (2 * S : ℝ) :=
  ComplementarySeq.pmepr_le_of_two_mscs hL hA hca f df i

/-- Family PMEPR upper bound for unimodular `(2, L, S)`-MSCSs with `0 < L`:
`PaperLib.InformationTheory.ComplementarySeq.setPmepr A f df ≤ (2 * S : ℝ)`. -/
theorem setPmepr_lemma_xin {L S : ℕ} (hL : 0 < L)
    {A : Fin 2 → Fin L → ℂ} (hA : ComplementarySeq.IsMultipleShiftComplementarySet 2 L S A)
    (hca : ∀ i : Fin 2, ∀ j : Fin L, ‖A i j‖ = 1) (f df : ℝ) :
    ComplementarySeq.setPmepr A f df ≤ (2 * S : ℝ) := by
  simpa using
    ComplementarySeq.setPmepr_le_of_isMultipleShiftComplementarySet (by decide) hL hA hca f df

/-- Normalized MSCS PMEPR upper bound under entrywise unit modulus: for a unimodular
`(M, L, S)`-MSCS with `0 < L`, every constituent sequence satisfies
`PaperLib.InformationTheory.ComplementarySeq.pmepr (A i) f df ≤ (M * S : ℝ)`. -/
theorem lemma_PMEPR {M L S : ℕ} (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : ComplementarySeq.IsMultipleShiftComplementarySet M L S A)
    (hca : ∀ i : Fin M, ∀ j : Fin L, ‖A i j‖ = 1) (f df : ℝ) (i : Fin M) :
    ComplementarySeq.pmepr (A i) f df ≤ (M * S : ℝ) :=
  ComplementarySeq.pmepr_le_of_isMultipleShiftComplementarySet hL hA hca f df i

/-- Normalized MSCS PMEPR upper bound under a total energy bound
`∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ (M * L : ℝ)`: for any `(M, L, S)`-MSCS with `0 < L`, every constituent
sequence satisfies
`PaperLib.InformationTheory.ComplementarySeq.pmepr (A i) f df ≤ (M * S : ℝ)`. -/
theorem lemma_PMEPR_of_energy_le {M L S : ℕ} (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : ComplementarySeq.IsMultipleShiftComplementarySet M L S A)
    (henergy : ∑ i : Fin M, ∑ j : Fin L, ‖A i j‖ ^ 2 ≤ (M * L : ℝ))
    (f df : ℝ) (i : Fin M) :
    ComplementarySeq.pmepr (A i) f df ≤ (M * S : ℝ) :=
  ComplementarySeq.pmepr_le_of_isMultipleShiftComplementarySet_of_energy_le
    hL hA henergy f df i

/-- Normalized family PMEPR upper bound for unimodular `(M, L, S)`-MSCSs with `0 < M` and
`0 < L`: `PaperLib.InformationTheory.ComplementarySeq.setPmepr A f df ≤ (M * S : ℝ)`. -/
theorem setPmepr_lemma_PMEPR {M L S : ℕ} (hM : 0 < M) (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : ComplementarySeq.IsMultipleShiftComplementarySet M L S A)
    (hca : ∀ i : Fin M, ∀ j : Fin L, ‖A i j‖ = 1) (f df : ℝ) :
    ComplementarySeq.setPmepr A f df ≤ (M * S : ℝ) :=
  ComplementarySeq.setPmepr_le_of_isMultipleShiftComplementarySet hM hL hA hca f df

/-- Normalized family PMEPR upper bound for `(M, L, S)`-MSCSs with `0 < M`, `0 < L`, and total
energy `∑ i, ∑ j, ‖A i j‖ ^ 2 ≤ (M * L : ℝ)`:
`PaperLib.InformationTheory.ComplementarySeq.setPmepr A f df ≤ (M * S : ℝ)`. -/
theorem setPmepr_lemma_PMEPR_of_energy_le {M L S : ℕ} (hM : 0 < M) (hL : 0 < L)
    {A : Fin M → Fin L → ℂ} (hA : ComplementarySeq.IsMultipleShiftComplementarySet M L S A)
    (henergy : ∑ i : Fin M, ∑ j : Fin L, ‖A i j‖ ^ 2 ≤ (M * L : ℝ)) (f df : ℝ) :
    ComplementarySeq.setPmepr A f df ≤ (M * S : ℝ) :=
  ComplementarySeq.setPmepr_le_of_pos hM A f df (M * S : ℝ) fun i ↦
    lemma_PMEPR_of_energy_le hL hA henergy f df i

end GeneralMscsPmepr

/-! ### Unimodularity and PMEPR Bounds for Single-Prime MSCSs -/

section SinglePrimePmepr

/-- Every entry of `Papers.arxiv_2305_04698.singlePrimePhaseSeq` has unit modulus. -/
theorem norm_singlePrimePhaseSeq (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hs₁ : 1 ≤ s) (hm : s ≤ m) (π : Equiv.Perm (Fin (m - s + 1)))
    (g : Fin m → ZMod lam) (g₀ : ZMod lam) (h : (Fin (s - 1) → Fin p) → ZMod lam)
    (γ : Fin p) (i : Fin (p ^ m)) :
    ‖singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ i‖ = 1 := by
  rw [singlePrimePhaseSeq_def, ComplementarySeq.norm_phaseCode]

/-- Single-sequence PMEPR upper bound `(p ^ s : ℝ)` for
`Papers.arxiv_2305_04698.singlePrimePhaseSeq`. -/
theorem pmepr_thm_main (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (f df : ℝ) (γ : Fin p) :
    ComplementarySeq.pmepr (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) f df ≤
      (p ^ s : ℝ) :=
  (lemma_PMEPR (Nat.pow_pos hp.pos) (thm_main p m s lam hp hdvd hs₁ hm π g g₀ h)
    (norm_singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df γ).trans_eq
    (cast_mul_pow_sub_one hs₁)

/-- Family PMEPR upper bound `(p ^ s : ℝ)` for `Papers.arxiv_2305_04698.singlePrimePhaseSeq`. -/
theorem setPmepr_thm_main (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (f df : ℝ) :
    ComplementarySeq.setPmepr (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df ≤
      (p ^ s : ℝ) :=
  (setPmepr_lemma_PMEPR hp.pos (Nat.pow_pos hp.pos)
    (thm_main p m s lam hp hdvd hs₁ hm π g g₀ h)
    (norm_singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df).trans_eq
    (cast_mul_pow_sub_one hs₁)

end SinglePrimePmepr

/-! ### Unimodularity and PMEPR Bounds for Multi-Prime MSCSs and GCSs -/

section MultiPrimePmepr

/-- Every entry of `Papers.arxiv_2305_04698.multiPrimePhaseSeq` has unit modulus. -/
theorem norm_multiPrimePhaseSeq {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam] (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1))) (g : ∀ α, Fin (m α) → ZMod lam)
    (g₀ : Fin k → ZMod lam) (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (γ : Fin (∏ α : Fin k, p α)) (idx : Fin (∏ α : Fin k, p α ^ m α)) :
    ‖multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ idx‖ = 1 := by
  rw [multiPrimePhaseSeq_def, ComplementarySeq.norm_phaseCode]

/-- Single-sequence PMEPR upper bound `(∏ α : Fin k, p α ^ s α : ℝ)` for
`Papers.arxiv_2305_04698.multiPrimePhaseSeq` under the block-coprimality condition. -/
theorem pmepr_thm_gen {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α)) (hdvd : ∀ α, p α ∣ lam)
    (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (hcop : ∀ n : ℕ, ∀ hn : n + 1 < k,
      Nat.Coprime (p ⟨n + 1, hn⟩ ^ (s ⟨n + 1, hn⟩ - 1))
        (∏ j : Fin (n + 1),
          p ⟨j.val, by omega⟩ ^ (m ⟨j.val, by omega⟩ - s ⟨j.val, by omega⟩ + 1)))
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (f df : ℝ) (γ : Fin (∏ α : Fin k, p α)) :
    ComplementarySeq.pmepr (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) f df ≤
      (∏ α : Fin k, p α ^ s α : ℝ) :=
  (lemma_PMEPR (prod_pow_pos p m)
    (thm_gen p m s lam hk hp hdvd hs₁ hm hcop π g g₀ h)
    (norm_multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df γ).trans_eq
    (cast_prod_mul_prod_pow_sub_one p s hs₁)

/-- Family PMEPR upper bound `(∏ α : Fin k, p α ^ s α : ℝ)` for
`Papers.arxiv_2305_04698.multiPrimePhaseSeq` under the block-coprimality condition. -/
theorem setPmepr_thm_gen {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α)) (hdvd : ∀ α, p α ∣ lam)
    (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (hcop : ∀ n : ℕ, ∀ hn : n + 1 < k,
      Nat.Coprime (p ⟨n + 1, hn⟩ ^ (s ⟨n + 1, hn⟩ - 1))
        (∏ j : Fin (n + 1),
          p ⟨j.val, by omega⟩ ^ (m ⟨j.val, by omega⟩ - s ⟨j.val, by omega⟩ + 1)))
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam) (f df : ℝ) :
    ComplementarySeq.setPmepr (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df ≤
      (∏ α : Fin k, p α ^ s α : ℝ) :=
  (setPmepr_lemma_PMEPR (Finset.prod_pos fun α _ ↦ (hp α).pos) (prod_pow_pos p m)
    (thm_gen p m s lam hk hp hdvd hs₁ hm hcop π g g₀ h)
    (norm_multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df).trans_eq
    (cast_prod_mul_prod_pow_sub_one p s hs₁)

/-- Single-sequence PMEPR upper bound `(∏ α : Fin k, p α ^ s α : ℝ)` for
`Papers.arxiv_2305_04698.multiPrimePhaseSeq` when the primes `p α` are pairwise distinct. -/
theorem pmepr_thm_gen_pairwise_ne {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α))
    (hdistinct : Pairwise (fun α β : Fin k ↦ p α ≠ p β))
    (hdvd : ∀ α, p α ∣ lam) (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (f df : ℝ) (γ : Fin (∏ α : Fin k, p α)) :
    ComplementarySeq.pmepr (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) f df ≤
      (∏ α : Fin k, p α ^ s α : ℝ) :=
  (lemma_PMEPR (prod_pow_pos p m)
    (thm_gen_pairwise_ne p m s lam hk hp hdistinct hdvd hs₁ hm π g g₀ h)
    (norm_multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df γ).trans_eq
    (cast_prod_mul_prod_pow_sub_one p s hs₁)

/-- Family PMEPR upper bound `(∏ α : Fin k, p α ^ s α : ℝ)` for
`Papers.arxiv_2305_04698.multiPrimePhaseSeq` when the primes `p α` are pairwise distinct. -/
theorem setPmepr_thm_gen_pairwise_ne {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α))
    (hdistinct : Pairwise (fun α β : Fin k ↦ p α ≠ p β))
    (hdvd : ∀ α, p α ∣ lam) (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam) (f df : ℝ) :
    ComplementarySeq.setPmepr (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df ≤
      (∏ α : Fin k, p α ^ s α : ℝ) :=
  (setPmepr_lemma_PMEPR (Finset.prod_pos fun α _ ↦ (hp α).pos) (prod_pow_pos p m)
    (thm_gen_pairwise_ne p m s lam hk hp hdistinct hdvd hs₁ hm π g g₀ h)
    (norm_multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df).trans_eq
    (cast_prod_mul_prod_pow_sub_one p s hs₁)

/-- Single-sequence Golay complementary set PMEPR upper bound `(∏ α : Fin k, p α : ℝ)` when
`s α = 1` for every block `α` (for arbitrary primes `p α` dividing `lam`). -/
theorem pmepr_remark_1 {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α)) (hdvd : ∀ α, p α ∣ lam)
    (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α) (hs_eq : ∀ α, s α = 1)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (f df : ℝ) (γ : Fin (∏ α : Fin k, p α)) :
    ComplementarySeq.pmepr (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) f df ≤
      (∏ α : Fin k, p α : ℝ) := by
  have hgcs := remark_1 p m s lam hk hp hdvd hs₁ hm hs_eq π g g₀ h
  have hca : ∀ γ' : Fin (∏ α : Fin k, p α), ∀ idx : Fin (∏ α : Fin k, p α ^ m α),
      ‖multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ' idx‖ = 1 :=
    norm_multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h
  have hle := ComplementarySeq.pmepr_le_of_isGolayComplementarySet
    (prod_pow_pos p m) hgcs hca f df γ
  simpa [Nat.cast_prod] using hle

/-- Family Golay complementary set PMEPR upper bound `(∏ α : Fin k, p α : ℝ)` when `s α = 1` for
every block `α` (for arbitrary primes `p α` dividing `lam`). -/
theorem setPmepr_remark_1 {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α)) (hdvd : ∀ α, p α ∣ lam)
    (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α) (hs_eq : ∀ α, s α = 1)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam) (f df : ℝ) :
    ComplementarySeq.setPmepr (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) f df ≤
      (∏ α : Fin k, p α : ℝ) := by
  have hgcs := remark_1 p m s lam hk hp hdvd hs₁ hm hs_eq π g g₀ h
  have hca : ∀ γ' : Fin (∏ α : Fin k, p α), ∀ idx : Fin (∏ α : Fin k, p α ^ m α),
      ‖multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ' idx‖ = 1 :=
    norm_multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h
  have hM : 0 < ∏ α : Fin k, p α := Finset.prod_pos fun α _ ↦ (hp α).pos
  have hle := ComplementarySeq.setPmepr_le_of_isGolayComplementarySet
    hM (prod_pow_pos p m) hgcs hca f df
  simpa [Nat.cast_prod] using hle

end MultiPrimePmepr

/-! ### Unimodularity and PMEPR Bounds for Extended Multi-Prime MSCSs -/

section ExtendedMultiPrimePmepr

/-- Every entry of `Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq` has unit modulus. -/
theorem norm_extendedMultiPrimePhaseSeq {k : ℕ} (p m : Fin k → ℕ) (p_ext lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam] (hm : ∀ α, 1 ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α))) (g : ∀ α, Fin (m α) → ZMod lam)
    (g₀ : Fin k → ZMod lam) (g_ext₁ g_ext₀ : ZMod lam)
    (γ : Fin (∏ α : Fin k, p α)) (idx : Fin (p_ext * ∏ α : Fin k, p α ^ m α)) :
    ‖extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀ γ idx‖ = 1 := by
  rw [extendedMultiPrimePhaseSeq_apply, ComplementarySeq.norm_kroneckerProd,
    ComplementarySeq.norm_phaseCode, norm_multiPrimePhaseSeq, mul_one]

/-- Single-sequence PMEPR upper bound `(p_ext * ∏ α : Fin k, p α : ℝ)` for
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq`. -/
theorem pmepr_thm_gen_2 {k : ℕ} (p m : Fin k → ℕ) (p_ext lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α)) (hp_ext : Nat.Prime p_ext)
    (hdistinct : ∀ α, p_ext ≠ p α) (hdvd : ∀ α, p α ∣ lam)
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (f df : ℝ) (γ : Fin (∏ α : Fin k, p α)) :
    ComplementarySeq.pmepr
        (extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀ γ) f df ≤
      (p_ext * ∏ α : Fin k, p α : ℝ) :=
  (lemma_PMEPR (mul_pos hp_ext.pos (prod_pow_pos p m))
    (thm_gen_2 p m p_ext lam hk hp hp_ext hdistinct hdvd hm π g g₀ g_ext₁ g_ext₀)
    (norm_extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀) f df γ).trans_eq
    (cast_prod_mul_ext p p_ext)

/-- Family PMEPR upper bound `(p_ext * ∏ α : Fin k, p α : ℝ)` for
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq`. -/
theorem setPmepr_thm_gen_2 {k : ℕ} (p m : Fin k → ℕ) (p_ext lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α)) (hp_ext : Nat.Prime p_ext)
    (hdistinct : ∀ α, p_ext ≠ p α) (hdvd : ∀ α, p α ∣ lam)
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (f df : ℝ) :
    ComplementarySeq.setPmepr
        (extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀) f df ≤
      (p_ext * ∏ α : Fin k, p α : ℝ) :=
  (setPmepr_lemma_PMEPR (Finset.prod_pos fun α _ ↦ (hp α).pos)
    (mul_pos hp_ext.pos (prod_pow_pos p m))
    (thm_gen_2 p m p_ext lam hk hp hp_ext hdistinct hdvd hm π g g₀ g_ext₁ g_ext₀)
    (norm_extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀) f df).trans_eq
    (cast_prod_mul_ext p p_ext)

/-- Single-sequence PMEPR upper bound `(∏ α : Fin (k + 1), p α : ℝ)` for
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq` indexed by pairwise distinct primes. -/
theorem pmepr_thm_gen_2_of_pairwise_ne {k : ℕ} (p : Fin (k + 1) → ℕ) (m : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α))
    (hdistinct : Pairwise (fun α β : Fin (k + 1) ↦ p α ≠ p β))
    (hdvd : ∀ α, p α ∣ lam) (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (f df : ℝ)
    (γ : Fin (∏ α : Fin k, p α.castSucc)) :
    ComplementarySeq.pmepr
        (extendedMultiPrimePhaseSeq (fun α ↦ p α.castSucc) m (p ⟨k, Nat.lt_succ_self k⟩) lam
          hm π g g₀ g_ext₁ g_ext₀ γ)
        f df ≤
      (∏ α : Fin (k + 1), p α : ℝ) :=
  (lemma_PMEPR
    (mul_pos (hp ⟨k, Nat.lt_succ_self k⟩).pos (prod_pow_pos (fun α ↦ p α.castSucc) m))
    (thm_gen_2_of_pairwise_ne p m lam hk hp hdistinct hdvd hm π g g₀ g_ext₁ g_ext₀)
    (norm_extendedMultiPrimePhaseSeq (fun α ↦ p α.castSucc) m (p ⟨k, Nat.lt_succ_self k⟩) lam
      hm π g g₀ g_ext₁ g_ext₀) f df γ).trans_eq
    (cast_prod_castSucc_mul_last p)

/-- Family PMEPR upper bound `(∏ α : Fin (k + 1), p α : ℝ)` for
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq` indexed by pairwise distinct primes. -/
theorem setPmepr_thm_gen_2_of_pairwise_ne {k : ℕ} (p : Fin (k + 1) → ℕ) (m : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α))
    (hdistinct : Pairwise (fun α β : Fin (k + 1) ↦ p α ≠ p β))
    (hdvd : ∀ α, p α ∣ lam) (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (f df : ℝ) :
    ComplementarySeq.setPmepr
        (extendedMultiPrimePhaseSeq (fun α ↦ p α.castSucc) m (p ⟨k, Nat.lt_succ_self k⟩) lam
          hm π g g₀ g_ext₁ g_ext₀)
        f df ≤
      (∏ α : Fin (k + 1), p α : ℝ) :=
  (setPmepr_lemma_PMEPR
    (Finset.prod_pos fun α _ ↦ (hp α.castSucc).pos)
    (mul_pos (hp ⟨k, Nat.lt_succ_self k⟩).pos (prod_pow_pos (fun α ↦ p α.castSucc) m))
    (thm_gen_2_of_pairwise_ne p m lam hk hp hdistinct hdvd hm π g g₀ g_ext₁ g_ext₀)
    (norm_extendedMultiPrimePhaseSeq (fun α ↦ p α.castSucc) m (p ⟨k, Nat.lt_succ_self k⟩) lam
      hm π g g₀ g_ext₁ g_ext₀) f df).trans_eq
    (cast_prod_castSucc_mul_last p)

end ExtendedMultiPrimePmepr

end Papers.arxiv_2305_04698
