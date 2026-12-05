module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Berk, Frank Trujillo, "On the
   ergodicity of infinite antisymmetric extensions of symmetric IETs", arXiv:2304.01868,
   https://arxiv.org/abs/2304.01868v1, DOI: https://doi.org/10.4171/jems/1635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01868.Defs
public import Papers.arxiv_2304_01868.SymmetricReturns

import Papers.arxiv_2304_01868.SymmetricIET
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyConeMeasure
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rauzy–Veech Induction and the Position of Subinterval Centers

Formalizes the renormalization analysis of subinterval centers and the interval midpoint inside
Rauzy–Veech towers for symmetric interval exchange transformations in Przemysław Berk and Frank
Trujillo, *"On the ergodicity of infinite antisymmetric extensions of symmetric IETs"*
(`arXiv:2304.01868v1`, *J. Eur. Math. Soc.*, 2025), under standard Lean axioms:

1. **Interior involution shift bounds at symmetric steps**:
   Using minimal symmetric returns from `Papers.arxiv_2304_01868.SymmetricReturns`, at every
   symmetric step `m` along an infinitely Rauzy–Veech inducible orbit starting at symmetric `π`
   (`2 ≤ Fintype.card 𝒜`) with total length tending to `0`, we have `rauzyVeechPermIter m π ℓ = π`
   and an integer shift `r` with `1 - (h^m_{tr} : ℤ) ≤ r ≤ (h^m_{br} : ℤ) - 1` conjugating
   `intervalInvolution (ietTotalLength (rauzyVeechLenIter m π ℓ))` to
   `(ietRealPerm π _ ^ r) ∘ intervalInvolution (ietTotalLength ℓ)` on the open induced domain.
2. **Positive symmetric Rauzy loop and center-projection bijection**:
   Appending a simple Type-0 cycle and a simple Type-1 cycle to a positive Rauzy loop at `π`
   produces a positive Rauzy loop `γ` at `π` along which `1 - (h^n_β : ℤ) ≤ r_n ≤ -1` for every
   `β : 𝒜`, forcing `rauzyProj π ℓ n` to map
   `{ietCenter π ℓ α | α : 𝒜} ∪ {ietTotalLength ℓ / 2}` onto
   `{rvCenter n π ℓ α | α : 𝒜} ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}` whenever the
   induced midpoint avoids induced left endpoints and centers.
3. **Measurable-target and simultaneous open-target renormalization theorems**:
   Combining the positive symmetric loop `γ`, full-measure avoidance of the `2 |𝒜|` proper
   midpoint hyperplanes, projective cylinder pullbacks, and ergodicity of normalized Rauzy–Veech
   induction yields both the per-target positive-measure measurable formulation and the
   simultaneous open-target formulation of the center-position lemma on `rvSimplexLebesgue 𝒜` and
   on `volume.restrict {x | IsPosLengthVec x}`.

## Main declarations

- `Papers.arxiv_2304_01868.exists_positive_symmetric_rauzyLoop`: existence of a positive Rauzy
  loop `γ` at any symmetric `π` (`2 ≤ Fintype.card 𝒜`) enforcing the center-projection identity.
- `Papers.arxiv_2304_01868.ae_exists_positions_of_centers_of_pos_measure`: per-target measurable
  simplex renormalization theorem on `rvSimplexLebesgue 𝒜`.
- `Papers.arxiv_2304_01868.ae_exists_positions_of_centers_of_pos_measure_posLength`: per-target
  measurable renormalization theorem on `volume.restrict {x | IsPosLengthVec x}`.
- `Papers.arxiv_2304_01868.ae_forall_open_exists_positions_of_centers`: simultaneous open-target
  simplex renormalization theorem on `rvSimplexLebesgue 𝒜`.
- `Papers.arxiv_2304_01868.ae_forall_open_exists_positions_of_centers_posLength`: simultaneous
  open-target renormalization theorem on `volume.restrict {x | IsPosLengthVec x}`.

## Source correspondence

- `one-half_v6_essential_one.tex` (`arXiv:2304.01868v1`), Section 6
  (`\label{sc:centers}`, Lemma 6.1 `\label{lem: positions_of_centers}` and
  `\label{eq: centerpositions}`): `exists_positive_symmetric_rauzyLoop`,
  `ae_exists_positions_of_centers_of_pos_measure`,
  `ae_forall_open_exists_positions_of_centers`.

## Formalization notes

In `arXiv:2304.01868v1`, Lemma 6.1 places the quantifier
*"For almost every symmetric IET $T = (\pi, \lambda)$"* before *"and for every subset
$A \subseteq \Lambda^{\mathcal{A}}$ of positive Lebesgue measure"*. Fixing $T = (\pi, \lambda)$
first and ranging over arbitrary measurable $A \subseteq \Lambda^{\mathcal{A}}$ of positive
Lebesgue measure does not hold literally, since the complement of the countable projected
Rauzy–Veech orbit of $(\pi, \lambda)$ has full measure in $\Lambda^{\mathcal{A}}$ and is never
visited. Both standard mathematically sound formulations are proved here:
`ae_exists_positions_of_centers_of_pos_measure` (fixing any measurable $A$ of positive simplex
Lebesgue measure first, giving a full-measure set of $\lambda$) and
`ae_forall_open_exists_positions_of_centers` (giving a single full-measure set of $\lambda$ that
works simultaneously for every open $U$ meeting $\Lambda^{\mathcal{A}}$, which directly covers the
open target sets used downstream). See `## Formalization Notes` in
`Papers/arxiv_2304_01868/README.md`.
-/

public section

namespace Papers.arxiv_2304_01868

open Dynamics Filter Function MeasureTheory PaperLib.Dynamics Set
open scoped ENNReal Matrix Pointwise Topology

/-! ### 1. Interior Involution Shift Invariant at Symmetric Steps -/

section InvolutionShift

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

omit [Nonempty 𝒜] in
private lemma ietTopLeft_eq_zero_of_coe_top_eq_zero {π : PermPair 𝒜} {α : 𝒜}
    (hα : (π.top α : ℕ) = 0) (ℓ : 𝒜 → ℝ) :
    ietTopLeft π ℓ α = 0 := by
  rw [ietTopLeft_def]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hα] at hβ
  omega

private lemma ietTopLeft_topRightLabel (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    ietTopLeft π ℓ (topRightLabel π) = ietTotalLength ℓ - ℓ (topRightLabel π) := by
  classical
  have hfilt : Finset.univ.filter (fun β : 𝒜 ↦ π.top β < π.top (topRightLabel π)) =
      Finset.univ.erase (topRightLabel π) := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      Fin.lt_def, coe_top_topRightLabel]
    exact ⟨fun h heq ↦ by rw [heq, coe_top_topRightLabel] at h; omega,
      fun hne ↦ by
        have hlt := (π.top β).isLt
        have hne' : (π.top β : ℕ) ≠ Fintype.card 𝒜 - 1 := fun heq ↦
          hne (π.top.injective (Fin.ext (heq.trans (coe_top_topRightLabel π).symm)))
        omega⟩
  rw [ietTopLeft_def, hfilt, ietTotalLength_apply]
  have hadd := Finset.add_sum_erase Finset.univ ℓ (Finset.mem_univ (topRightLabel π))
  linarith

private lemma ietMap_involution_typeZero {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) {x : ℝ} (hx : x ∈ Ioo 0 (ℓ (topRightLabel π))) :
    ietTotalLength ℓ - x ∈ ietTopSubinterval π ℓ (topRightLabel π) ∧
      ietMap π ℓ (ietTotalLength ℓ - x) = ℓ (topRightLabel π) - x := by
  have hleft := ietTopLeft_topRightLabel π ℓ
  have hright : ietTopRight π ℓ (topRightLabel π) = ietTotalLength ℓ := by
    rw [ietTopRight_eq_add, hleft]; ring
  have hmem : ietTotalLength ℓ - x ∈ ietTopSubinterval π ℓ (topRightLabel π) := by
    rw [mem_ietTopSubinterval_iff, hleft, hright]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hbot0 : ietTopLeft π.swap ℓ (topRightLabel π) = 0 :=
    ietTopLeft_eq_zero_of_coe_top_eq_zero (by simpa using hπ.coe_bot_topRightLabel) ℓ
  refine ⟨hmem, ?_⟩
  rw [ietMap_of_mem_ietTopSubinterval hℓ.nonneg hmem, ietTranslationVec_apply, hbot0, hleft]
  ring

private lemma ietMap_swap_involution_typeOne {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) {x : ℝ} (hx : x ∈ Ioo 0 (ℓ (botRightLabel π))) :
    ietTotalLength ℓ - x ∈ ietTopSubinterval π.swap ℓ (botRightLabel π) ∧
      ietMap π.swap ℓ (ietTotalLength ℓ - x) = ℓ (botRightLabel π) - x := by
  have hx' : x ∈ Ioo 0 (ℓ (topRightLabel π.swap)) := by simpa [topRightLabel_swap] using hx
  simpa [topRightLabel_swap] using ietMap_involution_typeZero hπ.swap hℓ hx'

private lemma zpow_neg_rauzyTowerHeightIter_eq_ietMap_swap {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) (m : ℕ) (β : 𝒜) {y : ℝ}
    (hy : y ∈ ietTopSubinterval (rauzyVeechPermIter m π ℓ).swap (rauzyVeechLenIter m π ℓ) β) :
    (ietRealPerm π hind.1.nonneg ^ (-(rauzyTowerHeightIter π ℓ m β : ℤ))) y =
      ietMap (rauzyVeechPermIter m π ℓ).swap (rauzyVeechLenIter m π ℓ) y := by
  set πm := rauzyVeechPermIter m π ℓ
  set ℓm := rauzyVeechLenIter m π ℓ
  have hℓm : IsPosLengthVec ℓm := hind.isPosLengthVec hπ hd m
  set z := ietMap πm.swap ℓm y
  have hz_mem : z ∈ ietTopSubinterval πm ℓm β := by
    have htr := ietMap_of_mem_ietTopSubinterval (π := πm.swap) hℓm.nonneg hy
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add] at hy ⊢
    rw [show z = y + ietTranslationVec πm.swap ℓm β from htr, ietTranslationVec_swap,
      Pi.neg_apply, ietTranslationVec_apply]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hit : (ietRealPerm π hind.1.nonneg ^ (rauzyTowerHeightIter π ℓ m β : ℤ)) z = y := by
    rw [ietRealPerm_zpow_natCast,
      iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ hd hind.1 (fun k _ ↦ hind.2 k) hz_mem,
      ietMap_ietMap_swap πm hℓm.nonneg y]
  have happ := congrArg (ietRealPerm π hind.1.nonneg ^ (-(rauzyTowerHeightIter π ℓ m β : ℤ))) hit
  rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
    at happ
  exact happ.symm

private lemma rauzyTowerHeightIter_mono_of_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hd : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (β : 𝒜) :
    rauzyTowerHeightIter π ℓ m₁ β ≤ rauzyTowerHeightIter π ℓ m₂ β := by
  rw [rauzyTowerHeightIter_eq_sum_cocycle_of_le π ℓ hle β]
  have hterm := Finset.single_le_sum
    (f := fun γ ↦ (rauzyVeechCocycleMatrix m₁ m₂ π ℓ γ β).toNat * rauzyTowerHeightIter π ℓ m₁ γ)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ β)
  have hdiag : 1 ≤ (rauzyVeechCocycleMatrix m₁ m₂ π ℓ β β).toNat := by
    have := hind.one_le_cocycleMatrix_diag hπ hd m₁ m₂ β; omega
  calc rauzyTowerHeightIter π ℓ m₁ β
      = 1 * rauzyTowerHeightIter π ℓ m₁ β := (one_mul _).symm
    _ ≤ (rauzyVeechCocycleMatrix m₁ m₂ π ℓ β β).toNat * rauzyTowerHeightIter π ℓ m₁ β :=
        Nat.mul_le_mul_right _ hdiag
    _ ≤ _ := hterm

private lemma rauzyTowerHeightIter_succ_elemAdd {π : PermPair 𝒜} (ℓ : 𝒜 → ℝ) (m : ℕ)
    {w l : 𝒜} (hne : w ≠ l) (hmat : rauzyVeechStepMatrix m π ℓ = elemAddMat w l) :
    rauzyTowerHeightIter π ℓ (m + 1) l =
      rauzyTowerHeightIter π ℓ m l + rauzyTowerHeightIter π ℓ m w := by
  classical
  rw [rauzyTowerHeightIter_succ, hmat]
  have hsum : ∀ γ : 𝒜, (elemAddMat w l γ l).toNat * rauzyTowerHeightIter π ℓ m γ =
      (if γ = l then rauzyTowerHeightIter π ℓ m γ else 0) +
        (if γ = w then rauzyTowerHeightIter π ℓ m γ else 0) := by
    intro γ
    rw [elemAddMat_apply]
    dsimp only
    by_cases h1 : γ = l
    · subst h1; simp [hne.symm]
    · by_cases h2 : γ = w
      · subst h2; simp [hne]
      · simp [h1, h2]
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [Nonempty 𝒜] in
private lemma ietTotalLength_le_of_label {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) (α : 𝒜) :
    ℓ α ≤ ietTotalLength ℓ := by
  rw [ietTotalLength_apply]
  exact Finset.single_le_sum (fun β _ ↦ (hℓ β).le) (Finset.mem_univ α)

private lemma eq_add_of_first_symmetric_return {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    {ℓ : 𝒜 → ℝ} {k₀ m n₁ : ℕ} (hk₀_lt : k₀ < m) (hn₁_ge1 : 1 ≤ n₁)
    (hk₀_perm : rauzyVeechPermIter k₀ π ℓ = π)
    (hsym_m : IsSymmetricPermPair (rauzyVeechPermIter m π ℓ))
    (hk₀_max : ∀ k : ℕ, k₀ < k → k < m → ¬ IsSymmetricPermPair (rauzyVeechPermIter k π ℓ))
    (hn₁_min : ∀ j : ℕ, 1 ≤ j → j < n₁ →
      ¬ IsSymmetricPermPair (rauzyVeechPermIter j π (rauzyVeechLenIter k₀ π ℓ)))
    (hn₁_perm : rauzyVeechPermIter n₁ π (rauzyVeechLenIter k₀ π ℓ) = π) :
    k₀ + n₁ = m := by
  have hshift : ∀ j : ℕ, rauzyVeechPermIter (k₀ + j) π ℓ =
      rauzyVeechPermIter j π (rauzyVeechLenIter k₀ π ℓ) := fun j ↦ by
    rw [rauzyVeechPermIter_def, rauzyVeechIter_add k₀ j π ℓ, hk₀_perm, ← rauzyVeechPermIter_def]
  rcases lt_trichotomy (k₀ + n₁) m with hlt | heq | hgt
  · exact absurd (by rw [hshift n₁, hn₁_perm]; exact hπ) (hk₀_max (k₀ + n₁) (by omega) hlt)
  · exact heq
  · have hm_eq : k₀ + (m - k₀) = m := by omega
    exact absurd (by rw [← hshift (m - k₀), hm_eq]; exact hsym_m)
      (hn₁_min (m - k₀) (by omega) (by omega))

/-- At every symmetric step `m` along an infinitely Rauzy–Veech inducible orbit starting at
symmetric `π` (`2 ≤ Fintype.card 𝒜`) with total length tending to `0`, the permutation returns
to `π` and there exists an integer shift `r` bounded by `1 - h^m_{tr} ≤ r ≤ h^m_{br} - 1`
conjugating the induced involution to the original involution on the open induced domain. -/
private theorem exists_involution_shift_at_symmetric_step {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    (htend : Tendsto (fun k ↦ ietTotalLength (rauzyVeechLenIter k π ℓ)) atTop (𝓝 0)) :
    ∀ m : ℕ, IsSymmetricPermPair (rauzyVeechPermIter m π ℓ) →
      rauzyVeechPermIter m π ℓ = π ∧
        ∃ r : ℤ,
          1 - (rauzyTowerHeightIter π ℓ m (topRightLabel π) : ℤ) ≤ r ∧
          r ≤ (rauzyTowerHeightIter π ℓ m (botRightLabel π) : ℤ) - 1 ∧
          ∀ x ∈ Ioo 0 (ietTotalLength (rauzyVeechLenIter m π ℓ)),
            intervalInvolution (ietTotalLength (rauzyVeechLenIter m π ℓ)) x =
              (ietRealPerm π hind.1.nonneg ^ r)
                (intervalInvolution (ietTotalLength ℓ) x) := by
  classical
  have hπ_irred := hπ.isIrreduciblePermPair hd
  have hne_tb : topRightLabel π ≠ botRightLabel π := hπ_irred.topRightLabel_ne_botRightLabel hd
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hsym_m
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨rfl, 0, by simp [rauzyTowerHeightIter_zero], by simp [rauzyTowerHeightIter_zero],
        fun x _ ↦ by simp⟩
    · let S : Finset ℕ := (Finset.range m).filter fun k ↦
        IsSymmetricPermPair (rauzyVeechPermIter k π ℓ)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.pos_of_ne_zero hm0), by simpa using hπ⟩⟩
      let k₀ : ℕ := S.max' hS_ne
      have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hS_ne
      have hk₀_lt : k₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
      have hk₀_sym : IsSymmetricPermPair (rauzyVeechPermIter k₀ π ℓ) :=
        (Finset.mem_filter.mp hk₀_mem).2
      have hk₀_max : ∀ k, k₀ < k → k < m → ¬ IsSymmetricPermPair (rauzyVeechPermIter k π ℓ) :=
        fun k hk1 hk2 hsym_k ↦ by
          have := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, hsym_k⟩)
          omega
      obtain ⟨hk₀_perm, r₀, hr₀_lo, hr₀_hi, hr₀_conj⟩ := ih k₀ hk₀_lt hk₀_sym
      set ℓ₀ := rauzyVeechLenIter k₀ π ℓ
      have hℓ₀_pos : IsPosLengthVec ℓ₀ := hind.isPosLengthVec hπ_irred hd k₀
      have hind₀ : IsInfinitelyRauzyInducible π ℓ₀ := by
        simpa [hk₀_perm, ℓ₀] using hind.iter hπ_irred hd k₀
      have htend₀ : Tendsto (fun j ↦ ietTotalLength (rauzyVeechLenIter j π ℓ₀)) atTop (𝓝 0) :=
        (htend.comp (tendsto_add_atTop_nat k₀)).congr fun j ↦ by
          dsimp only [Function.comp_apply]
          rw [add_comm j k₀, rauzyVeechLenIter_def, rauzyVeechIter_add k₀ j π ℓ, hk₀_perm,
            ← rauzyVeechLenIter_def]
      have hne₀ : ℓ₀ (topRightLabel π) ≠ ℓ₀ (botRightLabel π) := by
        simpa [hk₀_perm, ℓ₀] using hind.2 k₀
      rcases lt_or_gt_of_ne hne₀.symm with hlt0 | hlt1
      · obtain ⟨n₁, hn₁_ge1, hn₁_min, hn₁_perm, hn₁_len⟩ :=
          exists_first_symmetric_return_of_typeZero hπ hd hind₀ htend₀ hlt0
        have hkn_eq := eq_add_of_first_symmetric_return hπ hk₀_lt hn₁_ge1 hk₀_perm hsym_m hk₀_max
          hn₁_min hn₁_perm
        have hadd := rauzyVeechIter_add k₀ n₁ π ℓ
        rw [hkn_eq, hk₀_perm] at hadd
        have hm_perm : rauzyVeechPermIter m π ℓ = π := by
          rw [rauzyVeechPermIter_def, hadd, ← rauzyVeechPermIter_def, hn₁_perm]
        have hm_len : ietTotalLength (rauzyVeechLenIter m π ℓ) = ℓ₀ (topRightLabel π) := by
          rw [rauzyVeechLenIter_def, hadd, ← rauzyVeechLenIter_def, hn₁_len]
        have hht_br_succ := rauzyTowerHeightIter_succ_elemAdd (π := π) ℓ k₀ hne_tb
          (by rw [rauzyVeechStepMatrix_def, hk₀_perm, rauzyVeechMatrix_of_typeZero hlt0])
        have hht_br_mono := rauzyTowerHeightIter_mono_of_le hπ_irred hd hind
          (show k₀ + 1 ≤ m by omega) (botRightLabel π)
        have hpos_tr := rauzyTowerHeightIter_pos hπ_irred hd hind m (topRightLabel π)
        refine ⟨hm_perm, r₀ + (rauzyTowerHeightIter π ℓ k₀ (topRightLabel π) : ℤ), by omega,
          by omega, fun x hx ↦ ?_⟩
        rw [hm_len] at hx ⊢
        have hx₀ : x ∈ Ioo 0 (ietTotalLength ℓ₀) :=
          ⟨hx.1, hx.2.trans_le (ietTotalLength_le_of_label hℓ₀_pos (topRightLabel π))⟩
        obtain ⟨hmem_top, hmap_eq⟩ := ietMap_involution_typeZero hπ hℓ₀_pos hx
        have hmem_top' : ietTotalLength ℓ₀ - x ∈
            ietTopSubinterval (rauzyVeechPermIter k₀ π ℓ) (rauzyVeechLenIter k₀ π ℓ)
              (topRightLabel π) := by
          rwa [hk₀_perm]
        have hret := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred hd hind.1
          (fun k _ ↦ hind.2 k) hmem_top'
        rw [hk₀_perm] at hret
        have hconj₀ := hr₀_conj x hx₀
        rw [intervalInvolution_apply] at hconj₀ ⊢
        rw [← hmap_eq, ← hret, ← ietRealPerm_zpow_natCast π hind.1.nonneg, hconj₀,
          ← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
      · obtain ⟨n₁, hn₁_ge1, hn₁_min, hn₁_perm, hn₁_len⟩ :=
          exists_first_symmetric_return_of_typeOne hπ hd hind₀ htend₀ hlt1
        have hkn_eq := eq_add_of_first_symmetric_return hπ hk₀_lt hn₁_ge1 hk₀_perm hsym_m hk₀_max
          hn₁_min hn₁_perm
        have hadd := rauzyVeechIter_add k₀ n₁ π ℓ
        rw [hkn_eq, hk₀_perm] at hadd
        have hm_perm : rauzyVeechPermIter m π ℓ = π := by
          rw [rauzyVeechPermIter_def, hadd, ← rauzyVeechPermIter_def, hn₁_perm]
        have hm_len : ietTotalLength (rauzyVeechLenIter m π ℓ) = ℓ₀ (botRightLabel π) := by
          rw [rauzyVeechLenIter_def, hadd, ← rauzyVeechLenIter_def, hn₁_len]
        have hht_tr_succ := rauzyTowerHeightIter_succ_elemAdd (π := π) ℓ k₀ hne_tb.symm
          (by rw [rauzyVeechStepMatrix_def, hk₀_perm, rauzyVeechMatrix_of_typeOne hlt1])
        have hht_tr_mono := rauzyTowerHeightIter_mono_of_le hπ_irred hd hind
          (show k₀ + 1 ≤ m by omega) (topRightLabel π)
        have hpos_br := rauzyTowerHeightIter_pos hπ_irred hd hind m (botRightLabel π)
        refine ⟨hm_perm, r₀ - (rauzyTowerHeightIter π ℓ k₀ (botRightLabel π) : ℤ), by omega,
          by omega, fun x hx ↦ ?_⟩
        rw [hm_len] at hx ⊢
        have hx₀ : x ∈ Ioo 0 (ietTotalLength ℓ₀) :=
          ⟨hx.1, hx.2.trans_le (ietTotalLength_le_of_label hℓ₀_pos (botRightLabel π))⟩
        obtain ⟨hmem_bot, hmap_eq⟩ := ietMap_swap_involution_typeOne hπ hℓ₀_pos hx
        have hmem_bot' : ietTotalLength ℓ₀ - x ∈
            ietTopSubinterval (rauzyVeechPermIter k₀ π ℓ).swap (rauzyVeechLenIter k₀ π ℓ)
              (botRightLabel π) := by
          rwa [hk₀_perm]
        have hret := zpow_neg_rauzyTowerHeightIter_eq_ietMap_swap hπ_irred hd hind k₀
          (botRightLabel π) hmem_bot'
        rw [hk₀_perm] at hret
        have hconj₀ := hr₀_conj x hx₀
        rw [intervalInvolution_apply] at hconj₀ ⊢
        rw [← hmap_eq, ← hret, hconj₀, ← Equiv.Perm.mul_apply, ← zpow_add]
        congr 2; omega

end InvolutionShift

/-! ### 2. Positive Symmetric Rauzy Loop and Center-Projection Bijection -/

section PositiveSymmetricLoop

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma fvPathMat_replicate_false_symm [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜) (i j : 𝒜) :
    fvPathMat (List.replicate (Fintype.card 𝒜 - 1) false) π i j =
      (if i = j then 1 else 0) + (if i = topRightLabel π ∧ j ≠ topRightLabel π then 1 else 0) := by
  have hmat := rvPathMat_replicate_false (hπ.isIrreduciblePermPair hd) hd
  dsimp only at hmat
  rw [hπ.coe_bot_topRightLabel, Nat.sub_zero] at hmat
  have hij := congrArg (fun M : Matrix 𝒜 𝒜 ℤ ↦ M i j) hmat
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply] at hij
  rw [hij]
  congr 1
  by_cases hj : j = topRightLabel π
  · subst hj; simp [hπ.coe_bot_topRightLabel]
  · have hpos : 0 < (π.bot j : ℕ) := by
      have hne0 : (π.bot j : ℕ) ≠ 0 := fun h0 ↦
        hj (π.bot.injective (Fin.ext (h0.trans hπ.coe_bot_topRightLabel.symm)))
      omega
    simp [hj, hpos]

private lemma fvPathMat_replicate_true_symm [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜) (i j : 𝒜) :
    fvPathMat (List.replicate (Fintype.card 𝒜 - 1) true) π i j =
      (if i = j then 1 else 0) + (if i = botRightLabel π ∧ j ≠ botRightLabel π then 1 else 0) := by
  have hmap : (List.replicate (Fintype.card 𝒜 - 1) false).map (!·) =
      List.replicate (Fintype.card 𝒜 - 1) true := by simp
  have hsw := rvPathMat_swap (List.replicate (Fintype.card 𝒜 - 1) false) π.swap
  rw [PermPair.swap_swap, hmap] at hsw
  rw [hsw, fvPathMat_replicate_false_symm hπ.swap hd i j, topRightLabel_swap]

/-- Unified fixed-point projection lemma: if `y` lies in an open induced subinterval `I^n_β` and
satisfies `T^m(y) = L - y` with `m < 2 * h^n_β`, then `y = rauzyProj π ℓ n z` for some
`z ∈ Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}`. -/
private lemma mem_rauzyProj_image_centers_of_zpow_eq_involution {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π) {β : 𝒜} {y : ℝ}
    (hy : y ∈ Ioo (ietTopLeft π (rauzyVeechLenIter n π ℓ) β)
      (ietTopRight π (rauzyVeechLenIter n π ℓ) β))
    {m : ℕ} (hm : m < 2 * rauzyTowerHeightIter π ℓ n β)
    (heq : (ietRealPerm π hind.1.nonneg ^ (m : ℤ)) y =
      intervalInvolution (ietTotalLength ℓ) y) :
    y ∈ rauzyProj π ℓ n '' (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) := by
  have hπ_irred := hπ.isIrreduciblePermPair hd
  set ℓn := rauzyVeechLenIter n π ℓ
  have hℓn : IsPosLengthVec ℓn := hind.isPosLengthVec hπ_irred hd n
  have hne : ∀ k < n, rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
      rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)) := fun k _ ↦ hind.2 k
  have hy_sub : y ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) ℓn β := by
    rw [hperm, mem_ietTopSubinterval_iff]; exact Ioo_subset_Ico_self hy
  have horb_open : ∀ j < rauzyTowerHeightIter π ℓ n β,
      ∃ γ : 𝒜, (ietRealPerm π hind.1.nonneg ^ (j : ℤ)) y ∈
        Ioo (ietTopLeft π ℓ γ) (ietTopRight π ℓ γ) := by
    intro j hj
    obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ_irred hd
      hind.1 hne β hj
    obtain ⟨γ, hγ_sub, _⟩ := existsUnique_ietTopSubinterval_subset_of_iterate_of_forall_lt
      hπ_irred hd hind.1 hne β hj
    have hleft_mem : ietTopLeft (rauzyVeechPermIter n π ℓ) ℓn β ∈
        ietTopSubinterval (rauzyVeechPermIter n π ℓ) ℓn β := by
      rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add]
      exact ⟨le_rfl, by linarith [hℓn β]⟩
    have hleft_im : ietTopLeft (rauzyVeechPermIter n π ℓ) ℓn β + δ ∈ ietTopSubinterval π ℓ γ := by
      rw [← hδ _ hleft_mem]; exact hγ_sub ⟨_, hleft_mem, rfl⟩
    have hy_im : y + δ ∈ ietTopSubinterval π ℓ γ := by
      rw [← hδ y hy_sub]; exact hγ_sub ⟨y, hy_sub, rfl⟩
    rw [mem_ietTopSubinterval_iff] at hleft_im hy_im
    rw [hperm] at hleft_im
    refine ⟨γ, ?_⟩
    rw [ietRealPerm_zpow_natCast, hδ y hy_sub]
    exact ⟨lt_of_le_of_lt hleft_im.1 (by linarith [hy.1]), hy_im.2⟩
  let q : ℕ := m / 2
  have hq_lt : q < rauzyTowerHeightIter π ℓ n β := by omega
  set z : ℝ := (ietRealPerm π hind.1.nonneg ^ (q : ℤ)) y
  have hz_proj : rauzyProj π ℓ n z = y := by
    have hz_lvl : z ∈ (ietMap π ℓ)^[q] ''
        ietTopSubinterval (rauzyVeechPermIter n π ℓ) ℓn β :=
      ⟨y, hy_sub, by dsimp only [z]; rw [ietRealPerm_zpow_natCast]⟩
    obtain ⟨_, hinv, _⟩ := rauzyProj_mem_base_of_mem_level_of_forall_lt hπ_irred hd hind.1 hne
      hq_lt hz_lvl
    rw [← hinv]; dsimp only [z]
    rw [ietRealPerm_zpow_natCast]
    have hcancel : ∀ k : ℕ, ∀ w : ℝ, (ietMap π.swap ℓ)^[k] ((ietMap π ℓ)^[k] w) = w := by
      intro k
      induction k with
      | zero => intro w; rfl
      | succ k ih =>
        intro w
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          ietMap_swap_ietMap π hind.1.nonneg, ih]
    exact hcancel q y
  have hconj_q : (ietRealPerm π hind.1.nonneg ^ (-(q : ℤ)))
      (intervalInvolution (ietTotalLength ℓ) y) = intervalInvolution (ietTotalLength ℓ) z := by
    refine hπ.ietRealPerm_zpow_neg_intervalInvolution hind.1.nonneg fun j hj ↦ ?_
    obtain ⟨γ, hγ⟩ := horb_open j (hj.trans hq_lt)
    exact mem_iUnion.mpr ⟨γ, hγ⟩
  have hinv_z : intervalInvolution (ietTotalLength ℓ) z =
      (ietRealPerm π hind.1.nonneg ^ ((m : ℤ) - (q : ℤ))) y := by
    rw [← hconj_q, ← heq, ← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; omega
  refine ⟨z, ?_, hz_proj⟩
  by_cases heven : m % 2 = 0
  · right
    rw [mem_singleton_iff]
    rw [show (m : ℤ) - (q : ℤ) = (q : ℤ) by omega] at hinv_z
    change intervalInvolution (ietTotalLength ℓ) z = z at hinv_z
    rw [intervalInvolution_apply] at hinv_z; linarith
  · left
    rw [show (m : ℤ) - (q : ℤ) = 1 + (q : ℤ) by omega, zpow_add, zpow_one,
      Equiv.Perm.mul_apply] at hinv_z
    change intervalInvolution (ietTotalLength ℓ) z = ietRealPerm π hind.1.nonneg z at hinv_z
    rw [ietRealPerm_apply] at hinv_z
    obtain ⟨γ, hγ⟩ := horb_open q hq_lt
    have hrefl := hπ.intervalInvolution_ietMap_of_mem_Ioo hind.1.nonneg hγ
    rw [← hinv_z, intervalInvolution_involutive] at hrefl
    exact ⟨γ, by linarith⟩

/-- Center-projection bijection whenever a symmetric step `n` has a negative involution shift
`-k` with `1 ≤ k < h^n_β` for every `β : 𝒜` and the induced midpoint avoids induced left
endpoints and centers. -/
private lemma rauzyProj_centers_eq_of_neg_shift {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) {n : ℕ}
    (hperm : rauzyVeechPermIter n π ℓ = π) {k : ℕ}
    (hk_lt : ∀ β : 𝒜, k < rauzyTowerHeightIter π ℓ n β)
    (hshift : ∀ x ∈ Ioo 0 (ietTotalLength (rauzyVeechLenIter n π ℓ)),
      intervalInvolution (ietTotalLength (rauzyVeechLenIter n π ℓ)) x =
        (ietRealPerm π hind.1.nonneg ^ (-(k : ℤ))) (intervalInvolution (ietTotalLength ℓ) x))
    (hmid_left : ∀ α : 𝒜,
      ietTotalLength (rauzyVeechLenIter n π ℓ) / 2 ≠
        ietTopLeft π (rauzyVeechLenIter n π ℓ) α)
    (hmid_center : ∀ α : 𝒜,
      ietTotalLength (rauzyVeechLenIter n π ℓ) / 2 ≠ rvCenter n π ℓ α) :
    rauzyProj π ℓ n '' (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) =
      Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2} := by
  classical
  have hπ_irred := hπ.isIrreduciblePermPair hd
  set ℓn := rauzyVeechLenIter n π ℓ
  set Ln := ietTotalLength ℓn
  have hℓn : IsPosLengthVec ℓn := hind.isPosLengthVec hπ_irred hd n
  have hLn_pos : 0 < Ln := ietTotalLength_pos_of_pos hℓn
  have hne : ∀ j < n, rauzyVeechLenIter j π ℓ (topRightLabel (rauzyVeechPermIter j π ℓ)) ≠
      rauzyVeechLenIter j π ℓ (botRightLabel (rauzyVeechPermIter j π ℓ)) := fun j _ ↦ hind.2 j
  have hshift_fwd : ∀ x ∈ Ioo 0 Ln,
      (ietRealPerm π hind.1.nonneg ^ (k : ℤ)) (intervalInvolution Ln x) =
        intervalInvolution (ietTotalLength ℓ) x := fun x hx ↦ by
    have h := congrArg (ietRealPerm π hind.1.nonneg ^ (k : ℤ)) (hshift x hx)
    rwa [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one,
      id_eq] at h
  have hcenter_mem : ∀ α : 𝒜,
      rvCenter n π ℓ α ∈ rauzyProj π ℓ n ''
        (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) := by
    intro α
    have hc_eq : rvCenter n π ℓ α = ietCenter π ℓn α := by rw [rvCenter_def, hperm]
    have hc_Ioo : rvCenter n π ℓ α ∈ Ioo (ietTopLeft π ℓn α) (ietTopRight π ℓn α) := by
      rw [hc_eq, ietCenter_eq_left_add_half, ietTopRight_eq_add]
      exact ⟨by linarith [hℓn α], by linarith [hℓn α]⟩
    have hc_Ioo0 : rvCenter n π ℓ α ∈ Ioo 0 Ln := by
      have hsub := ietTopSubinterval_subset_ietInterval π hℓn.nonneg α (Ioo_subset_Ico_self hc_Ioo)
      rw [ietInterval_def] at hsub
      exact ⟨lt_of_le_of_lt (ietTopLeft_nonneg hℓn.nonneg α) hc_Ioo.1, hsub.2⟩
    have hTm_c : ietMap π ℓn (rvCenter n π ℓ α) = intervalInvolution Ln (rvCenter n π ℓ α) := by
      have hrefl := hπ.intervalInvolution_ietMap_of_mem_Ioo hℓn.nonneg hc_Ioo
      rw [← hc_eq] at hrefl
      rw [intervalInvolution_apply] at hrefl ⊢; linarith
    have hret_c : (ietRealPerm π hind.1.nonneg ^ (rauzyTowerHeightIter π ℓ n α : ℤ))
        (rvCenter n π ℓ α) = intervalInvolution Ln (rvCenter n π ℓ α) := by
      rw [ietRealPerm_zpow_natCast]
      have hmem_sub : rvCenter n π ℓ α ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) ℓn α := by
        rw [hperm, mem_ietTopSubinterval_iff]; exact Ioo_subset_Ico_self hc_Ioo
      have hret := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred hd hind.1 hne
        hmem_sub
      rwa [hperm, hTm_c] at hret
    have heq_c : (ietRealPerm π hind.1.nonneg ^
        ((k + rauzyTowerHeightIter π ℓ n α : ℕ) : ℤ)) (rvCenter n π ℓ α) =
        intervalInvolution (ietTotalLength ℓ) (rvCenter n π ℓ α) := by
      rw [Nat.cast_add, zpow_add, Equiv.Perm.mul_apply, hret_c]
      exact hshift_fwd _ hc_Ioo0
    exact mem_rauzyProj_image_centers_of_zpow_eq_involution hπ hd hind hperm hc_Ioo
      (by have := hk_lt α; omega) heq_c
  have hmid_mem : Ln / 2 ∈ rauzyProj π ℓ n ''
      (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) := by
    have hmid_int : Ln / 2 ∈ ietInterval ℓn := by
      rw [ietInterval_def, mem_Ico]; exact ⟨by linarith, by linarith⟩
    have hmid_u := (mem_iUnion_Ioo_ietTop_iff π hℓn.nonneg).mpr
      ⟨hmid_int, fun ⟨α, hα⟩ ↦ hmid_left α hα.symm⟩
    rw [mem_iUnion] at hmid_u
    obtain ⟨β, hβ⟩ := hmid_u
    have heq_mid : (ietRealPerm π hind.1.nonneg ^ (k : ℤ)) (Ln / 2) =
        intervalInvolution (ietTotalLength ℓ) (Ln / 2) := by
      have h := hshift_fwd (Ln / 2) ⟨by linarith, by linarith⟩
      rwa [intervalInvolution_midpoint] at h
    exact mem_rauzyProj_image_centers_of_zpow_eq_involution hπ hd hind hperm hβ
      (by have := hk_lt β; omega) heq_mid
  let S₀ : Finset ℝ := insert (ietTotalLength ℓ / 2) (Finset.univ.image (ietCenter π ℓ))
  let Sn : Finset ℝ := insert (Ln / 2) (Finset.univ.image (rvCenter n π ℓ))
  have hS₀_coe : (S₀ : Set ℝ) = Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2} := by
    ext x; simp [S₀, union_comm]
  have hSn_coe : (Sn : Set ℝ) = Set.range (rvCenter n π ℓ) ∪ {Ln / 2} := by
    ext x; simp [Sn, union_comm]
  have hsub : Sn ⊆ S₀.image (rauzyProj π ℓ n) := by
    intro y hy
    rw [Finset.mem_coe.symm] at hy ⊢
    rw [Finset.coe_image, hS₀_coe]
    rw [hSn_coe] at hy
    rcases hy with ⟨α, rfl⟩ | rfl
    · exact hcenter_mem α
    · exact hmid_mem
  have hinj_rv : Function.Injective (rvCenter n π ℓ) := fun α₁ α₂ heq ↦ by
    by_contra hne_α
    have h1 : rvCenter n π ℓ α₁ ∈ ietTopSubinterval π ℓn α₁ := by
      rw [rvCenter_def, hperm]; exact ietCenter_mem_ietTopSubinterval π hℓn α₁
    have h2 : rvCenter n π ℓ α₂ ∈ ietTopSubinterval π ℓn α₂ := by
      rw [rvCenter_def, hperm]; exact ietCenter_mem_ietTopSubinterval π hℓn α₂
    exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓn.nonneg hne_α)
      h1 (heq ▸ h2)
  have hSn_card : Sn.card = Fintype.card 𝒜 + 1 := by
    have hnot : Ln / 2 ∉ Finset.univ.image (rvCenter n π ℓ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun α hα ↦ hmid_center α hα.symm
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj_rv,
      Finset.card_univ]
  have hS₀_card : (S₀.image (rauzyProj π ℓ n)).card ≤ Sn.card := by
    calc (S₀.image (rauzyProj π ℓ n)).card
        ≤ S₀.card := Finset.card_image_le
      _ ≤ (Finset.univ.image (ietCenter π ℓ)).card + 1 := Finset.card_insert_le _ _
      _ ≤ Finset.univ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = Sn.card := by rw [Finset.card_univ, hSn_card]
  have heq_set := congrArg (fun F : Finset ℝ ↦ (F : Set ℝ))
    (Finset.eq_of_subset_of_card_le hsub hS₀_card).symm
  rwa [Finset.coe_image, hS₀_coe, hSn_coe] at heq_set

/-- **Positive Symmetric Rauzy Loop**: for any symmetric permutation pair `π` on an alphabet of
size `2 ≤ Fintype.card 𝒜`, there exists a positive Rauzy loop `γ` at `π` (`fvPathPerm γ π = π`
and `IsPositiveRauzyPath π γ`) such that whenever an infinitely Rauzy–Veech inducible orbit
`(π, ℓ)` with total length tending to `0` follows `γ` from `(π, ℓ_{n - |γ|})` to step `n` and the
induced midpoint avoids induced left endpoints and centers at step `n`, `rauzyProj π ℓ n` maps
`Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}` onto
`Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2}`. -/
theorem exists_positive_symmetric_rauzyLoop {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (hd : 2 ≤ Fintype.card 𝒜) :
    ∃ γ : List Bool,
      fvPathPerm γ π = π ∧
      IsPositiveRauzyPath π γ ∧
      ∀ {ℓ : 𝒜 → ℝ}, IsInfinitelyRauzyInducible π ℓ →
        Tendsto (fun k ↦ ietTotalLength (rauzyVeechLenIter k π ℓ)) atTop (𝓝 0) →
        ∀ {n : ℕ}, γ.length ≤ n →
          rvOrbitWord (rauzyVeechPermIter (n - γ.length) π ℓ)
            (rauzyVeechLenIter (n - γ.length) π ℓ) γ.length = γ →
          rauzyVeechPermIter (n - γ.length) π ℓ = π →
          (∀ α : 𝒜, ietTotalLength (rauzyVeechLenIter n π ℓ) / 2 ≠
            ietTopLeft π (rauzyVeechLenIter n π ℓ) α) →
          (∀ α : 𝒜, ietTotalLength (rauzyVeechLenIter n π ℓ) / 2 ≠ rvCenter n π ℓ α) →
          rauzyVeechPermIter n π ℓ = π ∧
            rauzyProj π ℓ n '' (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) =
              Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2} := by
  classical
  have hπ_irred := hπ.isIrreduciblePermPair hd
  obtain ⟨γ₀, _, hγ₀_perm, hγ₀_pos⟩ := exists_pos_rvLoop hπ_irred hd
  let d1 : ℕ := Fintype.card 𝒜 - 1
  let w₀ : List Bool := List.replicate d1 false
  let w₁ : List Bool := List.replicate d1 true
  let γ : List Bool := γ₀ ++ w₀ ++ w₁
  have hw₀_perm : fvPathPerm w₀ π = π := by
    have h := rvPathPerm_replicate_false π
    rwa [hπ.coe_bot_topRightLabel, Nat.sub_zero] at h
  have hw₁_perm : fvPathPerm w₁ π = π := by
    have h := rvPathPerm_replicate_true π
    rwa [hπ.coe_top_botRightLabel, Nat.sub_zero] at h
  have hγ_perm : fvPathPerm γ π = π := by
    dsimp only [γ]; rw [fvPathPerm_append, fvPathPerm_append, hγ₀_perm, hw₀_perm, hw₁_perm]
  have hγ_pos : IsPositiveRauzyPath π γ := by
    rw [isPositiveRauzyPath_iff]
    intro α β
    rw [show γ = γ₀ ++ (w₀ ++ w₁) from List.append_assoc γ₀ w₀ w₁,
      fvPathMat_append, hγ₀_perm, Matrix.mul_apply]
    have hterm := Finset.single_le_sum
      (f := fun δ : 𝒜 ↦ fvPathMat γ₀ π α δ * fvPathMat (w₀ ++ w₁) π δ β)
      (fun δ _ ↦ mul_nonneg (rvPathMat_entry_nonneg _ _ _ _) (rvPathMat_entry_nonneg _ _ _ _))
      (Finset.mem_univ β)
    have h1 := hγ₀_pos α β
    have h2 := one_le_fvPathMat_diag hπ_irred hd (w₀ ++ w₁) β
    nlinarith
  refine ⟨γ, hγ_perm, hγ_pos, ?_⟩
  intro ℓ hind htend n hgn hword hm_start_perm hmid_left hmid_center
  set m_start : ℕ := n - γ.length
  set m₀ : ℕ := m_start + γ₀.length
  set m₁ : ℕ := m₀ + d1
  have hlen_γ : γ.length = γ₀.length + (d1 + d1) := by
    simp [γ, w₀, w₁, List.length_append, List.length_replicate]
  have hm₁_add : m₁ + d1 = n := by omega
  have htie : ∀ m k, ∀ j < k,
      rauzyVeechLenIter j (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ)
        (topRightLabel (rauzyVeechPermIter j (rauzyVeechPermIter m π ℓ)
          (rauzyVeechLenIter m π ℓ))) ≠
      rauzyVeechLenIter j (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ)
        (botRightLabel (rauzyVeechPermIter j (rauzyVeechPermIter m π ℓ)
          (rauzyVeechLenIter m π ℓ))) := fun m _ j _ ↦ (hind.iter hπ_irred hd m).2 j
  have hword_split1 :
      rvOrbitWord (rauzyVeechPermIter m_start π ℓ) (rauzyVeechLenIter m_start π ℓ) γ₀.length =
        γ₀ ∧
      rvOrbitWord (rauzyVeechPermIter m₀ π ℓ) (rauzyVeechLenIter m₀ π ℓ) (d1 + d1) =
        w₀ ++ w₁ := by
    have h := hword
    rw [hlen_γ, rvOrbitWord_add] at h
    have hiter := rauzyVeechIter_add m_start γ₀.length π ℓ
    rw [show rauzyVeechPermIter γ₀.length (rauzyVeechPermIter m_start π ℓ)
        (rauzyVeechLenIter m_start π ℓ) = rauzyVeechPermIter m₀ π ℓ from
          (congrArg Prod.fst hiter).symm,
      show rauzyVeechLenIter γ₀.length (rauzyVeechPermIter m_start π ℓ)
        (rauzyVeechLenIter m_start π ℓ) = rauzyVeechLenIter m₀ π ℓ from
          (congrArg Prod.snd hiter).symm,
      show γ = γ₀ ++ (w₀ ++ w₁) from List.append_assoc γ₀ w₀ w₁] at h
    exact List.append_inj h (by simp)
  have hword_split2 :
      rvOrbitWord (rauzyVeechPermIter m₀ π ℓ) (rauzyVeechLenIter m₀ π ℓ) d1 = w₀ ∧
      rvOrbitWord (rauzyVeechPermIter m₁ π ℓ) (rauzyVeechLenIter m₁ π ℓ) d1 = w₁ := by
    have h := hword_split1.2
    rw [rvOrbitWord_add] at h
    have hiter := rauzyVeechIter_add m₀ d1 π ℓ
    rw [show rauzyVeechPermIter d1 (rauzyVeechPermIter m₀ π ℓ)
        (rauzyVeechLenIter m₀ π ℓ) = rauzyVeechPermIter m₁ π ℓ from
          (congrArg Prod.fst hiter).symm,
      show rauzyVeechLenIter d1 (rauzyVeechPermIter m₀ π ℓ)
        (rauzyVeechLenIter m₀ π ℓ) = rauzyVeechLenIter m₁ π ℓ from
          (congrArg Prod.snd hiter).symm] at h
    exact List.append_inj h (by simp [w₀])
  have hm₀_perm : rauzyVeechPermIter m₀ π ℓ = π := by
    have hp := (fvPathPerm_and_mat_rvOrbitWord (htie m_start γ₀.length)).1
    rw [hword_split1.1, hm_start_perm, hγ₀_perm] at hp
    rw [rauzyVeechPermIter_def, rauzyVeechIter_add m_start γ₀.length π ℓ,
      ← rauzyVeechPermIter_def, hm_start_perm]
    exact hp.symm
  have hm₁_pm := fvPathPerm_and_mat_rvOrbitWord (htie m₀ d1)
  rw [hword_split2.1, hm₀_perm] at hm₁_pm
  have hm₁_perm : rauzyVeechPermIter m₁ π ℓ = π := by
    rw [rauzyVeechPermIter_def, rauzyVeechIter_add m₀ d1 π ℓ, ← rauzyVeechPermIter_def, hm₀_perm]
    exact hm₁_pm.1.symm.trans hw₀_perm
  have hmat_m₀m₁ : rauzyVeechCocycleMatrix m₀ m₁ π ℓ = fvPathMat w₀ π := by
    rw [show m₁ = m₀ + d1 from rfl, rauzyVeechCocycleMatrix_add_shift, hm₀_perm]
    exact hm₁_pm.2.symm
  have hn_pm := fvPathPerm_and_mat_rvOrbitWord (htie m₁ d1)
  rw [hword_split2.2, hm₁_perm] at hn_pm
  have hn_perm : rauzyVeechPermIter n π ℓ = π := by
    rw [← hm₁_add, rauzyVeechPermIter_def, rauzyVeechIter_add m₁ d1 π ℓ,
      ← rauzyVeechPermIter_def, hm₁_perm]
    exact hn_pm.1.symm.trans hw₁_perm
  have hmat_m₁n : rauzyVeechCocycleMatrix m₁ n π ℓ = fvPathMat w₁ π := by
    rw [← hm₁_add, rauzyVeechCocycleMatrix_add_shift, hm₁_perm]
    exact hn_pm.2.symm
  have hL_m₁ : ietTotalLength (rauzyVeechLenIter m₁ π ℓ) =
      rauzyVeechLenIter m₀ π ℓ (topRightLabel π) := by
    have htr := congrFun (hind.cocycle_mulVec_lenIter_of_le hπ_irred hd (show m₀ ≤ m₁ by omega))
      (topRightLabel π)
    rw [hmat_m₀m₁, Matrix.mulVec, dotProduct] at htr
    rw [← htr, ietTotalLength_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.map_apply, fvPathMat_replicate_false_symm hπ hd (topRightLabel π) j]
    by_cases hj : j = topRightLabel π
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hL_n : ietTotalLength (rauzyVeechLenIter n π ℓ) =
      rauzyVeechLenIter m₁ π ℓ (botRightLabel π) := by
    have hbr := congrFun (hind.cocycle_mulVec_lenIter_of_le hπ_irred hd (show m₁ ≤ n by omega))
      (botRightLabel π)
    rw [hmat_m₁n, Matrix.mulVec, dotProduct] at hbr
    rw [← hbr, ietTotalLength_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.map_apply, fvPathMat_replicate_true_symm hπ hd (botRightLabel π) j]
    by_cases hj : j = botRightLabel π
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hht_m₁_br : rauzyTowerHeightIter π ℓ m₁ (botRightLabel π) =
      rauzyTowerHeightIter π ℓ m₀ (botRightLabel π) +
        rauzyTowerHeightIter π ℓ m₀ (topRightLabel π) := by
    have hne_tb : topRightLabel π ≠ botRightLabel π := hπ_irred.topRightLabel_ne_botRightLabel hd
    rw [show m₁ = m₀ + d1 from rfl, rauzyTowerHeightIter_add,
      show rauzyVeechCocycleMatrix m₀ (m₀ + d1) π ℓ = fvPathMat w₀ π from hmat_m₀m₁]
    have hterm : ∀ γ' : 𝒜, (fvPathMat w₀ π γ' (botRightLabel π)).toNat *
        rauzyTowerHeightIter π ℓ m₀ γ' =
        (if γ' = botRightLabel π then rauzyTowerHeightIter π ℓ m₀ γ' else 0) +
          (if γ' = topRightLabel π then rauzyTowerHeightIter π ℓ m₀ γ' else 0) := fun γ' ↦ by
      rw [fvPathMat_replicate_false_symm hπ hd γ' (botRightLabel π)]
      by_cases h1 : γ' = botRightLabel π
      · subst h1; simp [hne_tb.symm]
      · by_cases h2 : γ' = topRightLabel π
        · subst h2; simp [hne_tb, hne_tb.symm]
        · simp [h1, h2]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hht_n_ge : ∀ β : 𝒜,
      rauzyTowerHeightIter π ℓ m₁ (botRightLabel π) ≤ rauzyTowerHeightIter π ℓ n β := by
    intro β
    rw [rauzyTowerHeightIter_eq_sum_cocycle_of_le π ℓ (show m₁ ≤ n by omega) β, hmat_m₁n]
    have hterm := Finset.single_le_sum
      (f := fun γ' : 𝒜 ↦ (fvPathMat w₁ π γ' β).toNat * rauzyTowerHeightIter π ℓ m₁ γ')
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (botRightLabel π))
    have h1 : (fvPathMat w₁ π (botRightLabel π) β).toNat = 1 := by
      rw [fvPathMat_replicate_true_symm hπ hd (botRightLabel π) β]
      by_cases hβ : β = botRightLabel π
      · subst hβ; simp
      · simp [hβ, Ne.symm hβ]
    rwa [h1, one_mul] at hterm
  obtain ⟨_, r₀, hr₀_lo, hr₀_hi, hr₀_conj⟩ :=
    exists_involution_shift_at_symmetric_step hπ hd hind htend m₀ (by rwa [hm₀_perm])
  let r₁ : ℤ := r₀ + (rauzyTowerHeightIter π ℓ m₀ (topRightLabel π) : ℤ)
  have hr₁_conj : ∀ x ∈ Ioo 0 (ietTotalLength (rauzyVeechLenIter m₁ π ℓ)),
      intervalInvolution (ietTotalLength (rauzyVeechLenIter m₁ π ℓ)) x =
        (ietRealPerm π hind.1.nonneg ^ r₁) (intervalInvolution (ietTotalLength ℓ) x) := by
    intro x hx
    rw [hL_m₁] at hx ⊢
    have hℓ₀_pos := hind.isPosLengthVec hπ_irred hd m₀
    have hx₀ : x ∈ Ioo 0 (ietTotalLength (rauzyVeechLenIter m₀ π ℓ)) :=
      ⟨hx.1, hx.2.trans_le (ietTotalLength_le_of_label hℓ₀_pos (topRightLabel π))⟩
    obtain ⟨hmem_top, hmap_eq⟩ := ietMap_involution_typeZero hπ hℓ₀_pos hx
    have hmem_top' : ietTotalLength (rauzyVeechLenIter m₀ π ℓ) - x ∈
        ietTopSubinterval (rauzyVeechPermIter m₀ π ℓ) (rauzyVeechLenIter m₀ π ℓ)
          (topRightLabel π) := by
      rwa [hm₀_perm]
    have hret := iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt hπ_irred hd hind.1
      (fun j _ ↦ hind.2 j) hmem_top'
    rw [hm₀_perm] at hret
    have hconj₀ := hr₀_conj x hx₀
    rw [intervalInvolution_apply] at hconj₀ ⊢
    rw [← hmap_eq, ← hret, ← ietRealPerm_zpow_natCast π hind.1.nonneg, hconj₀,
      ← Equiv.Perm.mul_apply, ← zpow_add, add_comm]
  let rn : ℤ := r₁ - (rauzyTowerHeightIter π ℓ m₁ (botRightLabel π) : ℤ)
  let kn : ℕ := (-rn).toNat
  have hkn_eq : -(kn : ℤ) = rn := by omega
  have hkn_lt : ∀ β : 𝒜, kn < rauzyTowerHeightIter π ℓ n β := fun β ↦ by
    have := hht_n_ge β; omega
  have hrn_conj : ∀ x ∈ Ioo 0 (ietTotalLength (rauzyVeechLenIter n π ℓ)),
      intervalInvolution (ietTotalLength (rauzyVeechLenIter n π ℓ)) x =
        (ietRealPerm π hind.1.nonneg ^ (-(kn : ℤ))) (intervalInvolution (ietTotalLength ℓ) x) := by
    intro x hx
    rw [hL_n] at hx ⊢
    rw [hkn_eq]
    have hℓ₁_pos := hind.isPosLengthVec hπ_irred hd m₁
    have hx₁ : x ∈ Ioo 0 (ietTotalLength (rauzyVeechLenIter m₁ π ℓ)) :=
      ⟨hx.1, hx.2.trans_le (ietTotalLength_le_of_label hℓ₁_pos (botRightLabel π))⟩
    obtain ⟨hmem_bot, hmap_eq⟩ := ietMap_swap_involution_typeOne hπ hℓ₁_pos hx
    have hmem_bot' : ietTotalLength (rauzyVeechLenIter m₁ π ℓ) - x ∈
        ietTopSubinterval (rauzyVeechPermIter m₁ π ℓ).swap (rauzyVeechLenIter m₁ π ℓ)
          (botRightLabel π) := by
      rwa [hm₁_perm]
    have hret := zpow_neg_rauzyTowerHeightIter_eq_ietMap_swap hπ_irred hd hind m₁
      (botRightLabel π) hmem_bot'
    rw [hm₁_perm] at hret
    have hconj₁ := hr₁_conj x hx₁
    rw [intervalInvolution_apply] at hconj₁ ⊢
    rw [← hmap_eq, ← hret, hconj₁, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2; omega
  exact ⟨hn_perm,
    rauzyProj_centers_eq_of_neg_shift hπ hd hind hn_perm hkn_lt hrn_conj hmid_left hmid_center⟩

end PositiveSymmetricLoop

/-! ### 3. Hyperplane Avoidance, Cylinder Pullbacks, and Ergodic Renormalization -/

section GoodCenterTarget

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Open full-measure locus of length vectors whose midpoint avoids all top left endpoints and
subinterval centers. -/
private def goodCenterTarget (π : PermPair 𝒜) : Set (𝒜 → ℝ) :=
  {v : 𝒜 → ℝ | (∀ α : 𝒜, ietTotalLength v / 2 ≠ ietTopLeft π v α) ∧
    (∀ α : 𝒜, ietTotalLength v / 2 ≠ ietCenter π v α)}

private lemma isOpen_goodCenterTarget (π : PermPair 𝒜) : IsOpen (goodCenterTarget π) := by
  have hcont_tot : Continuous (ietTotalLength (𝒜 := 𝒜)) := by
    have heq : (ietTotalLength (𝒜 := 𝒜)) = fun v ↦ ∑ β : 𝒜, v β :=
      funext fun v ↦ ietTotalLength_apply v
    rw [heq]; fun_prop
  have hcont_left : ∀ α : 𝒜, Continuous fun v : 𝒜 → ℝ ↦ ietTopLeft π v α := fun α ↦ by
    have heq : (fun v : 𝒜 → ℝ ↦ ietTopLeft π v α) =
        fun v ↦ ∑ β ∈ Finset.univ.filter (fun β ↦ π.top β < π.top α), v β :=
      funext fun v ↦ ietTopLeft_def π v α
    rw [heq]; fun_prop
  have hcont_center : ∀ α : 𝒜, Continuous fun v : 𝒜 → ℝ ↦ ietCenter π v α := fun α ↦ by
    have heq : (fun v : 𝒜 → ℝ ↦ ietCenter π v α) = fun v ↦ ietTopLeft π v α + v α / 2 :=
      funext fun v ↦ ietCenter_eq_left_add_half π v α
    rw [heq]; exact (hcont_left α).add ((continuous_apply α).div_const 2)
  have heq : goodCenterTarget π =
      (⋂ α : 𝒜, {v : 𝒜 → ℝ | ietTotalLength v / 2 ≠ ietTopLeft π v α}) ∩
      (⋂ α : 𝒜, {v : 𝒜 → ℝ | ietTotalLength v / 2 ≠ ietCenter π v α}) := by
    ext v; simp [goodCenterTarget]
  rw [heq]
  exact (isOpen_iInter_of_finite fun α ↦ isOpen_ne_fun (hcont_tot.div_const 2) (hcont_left α)).inter
    (isOpen_iInter_of_finite fun α ↦ isOpen_ne_fun (hcont_tot.div_const 2) (hcont_center α))

private lemma ietTopLeft_smul (π : PermPair 𝒜) (c : ℝ) (v : 𝒜 → ℝ) (α : 𝒜) :
    ietTopLeft π (c • v) α = c * ietTopLeft π v α := by
  rw [ietTopLeft_def, ietTopLeft_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma ietCenter_smul (π : PermPair 𝒜) (c : ℝ) (v : 𝒜 → ℝ) (α : 𝒜) :
    ietCenter π (c • v) α = c * ietCenter π v α := by
  rw [ietCenter_eq_left_add_half, ietCenter_eq_left_add_half, ietTopLeft_smul, Pi.smul_apply,
    smul_eq_mul]; ring

private lemma goodCenterTarget_smul_iff (π : PermPair 𝒜) {c : ℝ} (hc : c ≠ 0) (v : 𝒜 → ℝ) :
    c • v ∈ goodCenterTarget π ↔ v ∈ goodCenterTarget π := by
  simp only [goodCenterTarget, mem_ofPred_eq, ietTotalLength_smul, ietTopLeft_smul,
    ietCenter_smul, mul_div_assoc, ne_eq, mul_eq_mul_left_iff, hc, or_false]

private lemma volume_compl_goodCenterTarget_eq_zero (π : PermPair 𝒜)
    (hd : 2 ≤ Fintype.card 𝒜) :
    (volume : Measure (𝒜 → ℝ)) (goodCenterTarget π)ᶜ = 0 := by
  classical
  let fL (α : 𝒜) : (𝒜 → ℝ) →ₗ[ℝ] ℝ :=
    ∑ β : 𝒜, ((1 / 2 : ℝ) - if π.top β < π.top α then 1 else 0) • LinearMap.proj β
  let fC (α : 𝒜) : (𝒜 → ℝ) →ₗ[ℝ] ℝ :=
    ∑ β : 𝒜, ((1 / 2 : ℝ) - (if π.top β < π.top α then 1 else 0) -
      (if β = α then 1 / 2 else 0)) • LinearMap.proj β
  have hfL_apply : ∀ α v, fL α v = ietTotalLength v / 2 - ietTopLeft π v α := fun α v ↦ by
    simp only [fL, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      ietTotalLength_apply, ietTopLeft_def, Finset.sum_div, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; split_ifs <;> ring
  have hfC_apply : ∀ α v, fC α v = ietTotalLength v / 2 - ietCenter π v α := fun α v ↦ by
    simp only [fC, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      ietCenter_eq_left_add_half, ietTotalLength_apply, ietTopLeft_def, Finset.sum_div,
      Finset.sum_filter]
    have hα_term : v α / 2 = ∑ β : 𝒜, (if β = α then (1 / 2 : ℝ) else 0) * v β := by
      rw [Finset.sum_eq_single α]
      · simp; ring
      · intro β _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ α) h
    rw [hα_term, ← sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_; split_ifs <;> ring
  have hsub : (goodCenterTarget π)ᶜ ⊆
      (⋃ α : 𝒜, (LinearMap.ker (fL α) : Set (𝒜 → ℝ))) ∪
      (⋃ α : 𝒜, (LinearMap.ker (fC α) : Set (𝒜 → ℝ))) := by
    intro v hv
    simp only [goodCenterTarget, mem_compl_iff, mem_ofPred_eq, not_and_or, not_forall,
      not_not] at hv
    rcases hv with ⟨α, hα⟩ | ⟨α, hα⟩
    · exact Or.inl (mem_iUnion.mpr ⟨α, by
        rw [SetLike.mem_coe, LinearMap.mem_ker, hfL_apply, hα, sub_self]⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨α, by
        rw [SetLike.mem_coe, LinearMap.mem_ker, hfC_apply, hα, sub_self]⟩)
  refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun α ↦ ?_)
    (measure_iUnion_null fun α ↦ ?_))
  · refine Measure.addHaar_submodule volume (LinearMap.ker (fL α)) fun htop ↦ ?_
    have hmem : (Pi.single α 1 : 𝒜 → ℝ) ∈ LinearMap.ker (fL α) := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at hmem
    have hval : fL α (Pi.single α 1) = 1 / 2 := by
      simp only [fL, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ α) h
    rw [hval] at hmem; norm_num at hmem
  · refine Measure.addHaar_submodule volume (LinearMap.ker (fC α)) fun htop ↦ ?_
    obtain ⟨β, hβα⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card 𝒜) α
    have hmem : (Pi.single β 1 : 𝒜 → ℝ) ∈ LinearMap.ker (fC α) := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at hmem
    have hval : fC α (Pi.single β 1) = (1 / 2 : ℝ) - (if π.top β < π.top α then 1 else 0) := by
      simp only [fC, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single β]
      · simp [hβα]
      · intro γ _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ β) h
    rw [hval] at hmem; split_ifs at hmem <;> norm_num at hmem

end GoodCenterTarget

section ErgodicRenormalization

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma exists_strictMono_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ k : ℕ, m k ∈ S := by
  have hex : ∀ b : ℕ, ∃ n : ℕ, b < n ∧ n ∈ S := fun b ↦ by
    obtain ⟨n, hnS, hgt⟩ := hS.exists_gt b; exact ⟨n, hgt, hnS⟩
  let f : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex prev).choose
  have hf_lt : ∀ k : ℕ, f k < f (k + 1) := fun k ↦ (hex (f k)).choose_spec.1
  have hf_mem : ∀ k : ℕ, f k ∈ S := fun k ↦ by
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ r => exact (hex (f r)).choose_spec.2
  exact ⟨f, strictMono_nat_of_lt_succ hf_lt, hf_mem⟩

private lemma rvSimplexLebesgue_compl_goodCenterTarget_eq_zero (π : PermPair 𝒜)
    (hd : 2 ≤ Fintype.card 𝒜) :
    rvSimplexLebesgue 𝒜 (goodCenterTarget π)ᶜ = 0 := by
  have hcone_sub : rvConeOver (goodCenterTarget π)ᶜ ⊆ (goodCenterTarget π)ᶜ := by
    intro x hx
    rw [mem_rvConeOver_iff] at hx
    obtain ⟨hproj, hx_pos⟩ := hx
    have htot_ne : ietTotalLength x ≠ 0 := (ietTotalLength_pos_of_pos hx_pos).ne'
    have hx_eq : x = ietTotalLength x • rvProj x := by rw [rvProj_def, smul_inv_smul₀ htot_ne]
    intro hx_good
    rw [hx_eq, goodCenterTarget_smul_iff π htot_ne] at hx_good
    exact hproj hx_good
  have hcone0 : volume (rvConeOver (goodCenterTarget π)ᶜ) = 0 :=
    measure_mono_null hcone_sub (volume_compl_goodCenterTarget_eq_zero π hd)
  exact rvSimplexLebesgue_ac_rvSimplexMeasure
    ((rvSimplexMeasure_eq_zero_iff_volume_cone (isOpen_goodCenterTarget π).measurableSet.compl).mpr
      hcone0)

private lemma rvOrbitWord_pos_smul (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) {c : ℝ} (hc : 0 < c)
    (k : ℕ) :
    rvOrbitWord π (c • ℓ) k = rvOrbitWord π ℓ k := by
  induction k with
  | zero => simp [rvOrbitWord_zero]
  | succ k ih =>
    rw [rvOrbitWord_succ, rvOrbitWord_succ, ih]
    have hiter := rauzyVeechIter_pos_smul k π ℓ hc
    have hperm : rauzyVeechPermIter k π (c • ℓ) = rauzyVeechPermIter k π ℓ := by
      rw [rauzyVeechPermIter_def, hiter]
    have hlen : rauzyVeechLenIter k π (c • ℓ) = c • rauzyVeechLenIter k π ℓ := by
      rw [rauzyVeechLenIter_def, hiter]
    rw [hperm, hlen]
    congr 2
    simp only [Pi.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hc]

/-- Visiting `{π} ×ˢ (rvProjAction (rvPathMatReal γ π) '' (S ∩ goodCenterTarget π))` at step `m`
produces a valid loop landing at `n = m + γ.length` in `S ∩ goodCenterTarget π`. -/
private lemma visit_loop_of_mem_rvProjAction {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hd : 2 ≤ Fintype.card 𝒜) {γ : List Bool} (hγ_perm : fvPathPerm γ π = π)
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    {S : Set (𝒜 → ℝ)} (hS_sub : S ⊆ rvSimplex 𝒜) {m : ℕ}
    (hm_perm : rauzyVeechPermIter m π ℓ = π)
    (hm_mem : rvProj (rauzyVeechLenIter m π ℓ) ∈
      rvProjAction (rvPathMatReal γ π) '' (S ∩ goodCenterTarget π)) :
    let n := m + γ.length
    rauzyVeechPermIter n π ℓ = π ∧
      rvProj (rauzyVeechLenIter n π ℓ) ∈ S ∧
      rvOrbitWord (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) γ.length = γ ∧
      rauzyVeechLenIter n π ℓ ∈ goodCenterTarget π := by
  intro n
  obtain ⟨v, ⟨hvS, hv_good⟩, hv_eq⟩ := hm_mem
  have hv_pos : IsPosLengthVec v := (hS_sub hvS).1
  set w := rauzyVeechLenIter m π ℓ
  have hw_pos : IsPosLengthVec w := hind.isPosLengthVec hπ hd m
  set u := (fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ v
  obtain ⟨hu_pos, _, hu_word, hu_perm, hu_len, _⟩ :=
    rauzyVeechIter_of_fvPathMat_mulVec hπ hd γ hv_pos
  have hwt_pos : 0 < ietTotalLength w := ietTotalLength_pos_of_pos hw_pos
  have hut_pos : 0 < ietTotalLength u := ietTotalLength_pos_of_pos hu_pos
  let c : ℝ := ietTotalLength w / ietTotalLength u
  have hc_pos : 0 < c := div_pos hwt_pos hut_pos
  have hw_eq : w = c • u := by
    have hproj_eq : rvProj w = rvProj u := by
      simpa [rvProjAction_def, rvPathMatReal_def, u] using hv_eq.symm
    calc w = ietTotalLength w • rvProj w := by rw [rvProj_def, smul_inv_smul₀ hwt_pos.ne']
      _ = ietTotalLength w • rvProj u := by rw [hproj_eq]
      _ = ietTotalLength w • ((ietTotalLength u)⁻¹ • u) := by rw [rvProj_def]
      _ = c • u := by rw [smul_smul]; dsimp only [c]; rw [div_eq_mul_inv]
  have hiter_n : rauzyVeechIter n π ℓ = (rauzyVeechPermIter γ.length π u,
      c • rauzyVeechLenIter γ.length π u) := by
    rw [show n = m + γ.length from rfl, rauzyVeechIter_add m γ.length π ℓ, hm_perm,
      show rauzyVeechLenIter m π ℓ = c • u from hw_eq, rauzyVeechIter_pos_smul γ.length π u hc_pos]
  have hn_perm : rauzyVeechPermIter n π ℓ = π := by
    rw [rauzyVeechPermIter_def, hiter_n]; dsimp only; rw [hu_perm, hγ_perm]
  have hn_len : rauzyVeechLenIter n π ℓ = c • v := by
    rw [rauzyVeechLenIter_def, hiter_n]; dsimp only; rw [hu_len]
  refine ⟨hn_perm, ?_, ?_, ?_⟩
  · rw [hn_len, rvProj_smul hc_pos, rvProj_eq_self (hS_sub hvS)]; exact hvS
  · rw [hm_perm, hw_eq, rvOrbitWord_pos_smul π u hc_pos γ.length]; exact hu_word
  · rw [hn_len, goodCenterTarget_smul_iff π hc_pos.ne']; exact hv_good

private lemma strictMono_centers_of_infinite_visits {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {γ : List Bool} (hγ_perm : fvPathPerm γ π = π)
    (hγ_spec : ∀ {ℓ : 𝒜 → ℝ}, IsInfinitelyRauzyInducible π ℓ →
      Tendsto (fun k ↦ ietTotalLength (rauzyVeechLenIter k π ℓ)) atTop (𝓝 0) →
      ∀ {n : ℕ}, γ.length ≤ n →
        rvOrbitWord (rauzyVeechPermIter (n - γ.length) π ℓ)
          (rauzyVeechLenIter (n - γ.length) π ℓ) γ.length = γ →
        rauzyVeechPermIter (n - γ.length) π ℓ = π →
        (∀ α : 𝒜, ietTotalLength (rauzyVeechLenIter n π ℓ) / 2 ≠
          ietTopLeft π (rauzyVeechLenIter n π ℓ) α) →
        (∀ α : 𝒜, ietTotalLength (rauzyVeechLenIter n π ℓ) / 2 ≠ rvCenter n π ℓ α) →
        rauzyVeechPermIter n π ℓ = π ∧
          rauzyProj π ℓ n '' (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) =
            Set.range (rvCenter n π ℓ) ∪ {ietTotalLength (rauzyVeechLenIter n π ℓ) / 2})
    {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    {S : Set (𝒜 → ℝ)} (hS_sub : S ⊆ rvSimplex 𝒜)
    (hinf : {m : ℕ | rauzyVeechPermIter m π ℓ = π ∧
      rvProj (rauzyVeechLenIter m π ℓ) ∈
        rvProjAction (rvPathMatReal γ π) '' (S ∩ goodCenterTarget π)}.Infinite) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k : ℕ,
      γ.length ≤ n k ∧
      rauzyVeechPermIter (n k) π ℓ = π ∧
      rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ S ∧
      rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
        (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ ∧
      rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) =
        Set.range (rvCenter (n k) π ℓ) ∪
          {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2} := by
  have hπ_irred := hπ.isIrreduciblePermPair hd
  obtain ⟨mSeq, hm_strict, hm_mem⟩ := exists_strictMono_of_infinite hinf
  refine ⟨fun k ↦ mSeq k + γ.length, fun a b hab ↦ Nat.add_lt_add_right (hm_strict hab) _, ?_⟩
  intro k
  obtain ⟨hm_perm, hm_B⟩ := hm_mem k
  obtain ⟨hn_perm, hn_S, hn_word, hn_good⟩ :=
    visit_loop_of_mem_rvProjAction hπ_irred hd hγ_perm hind hS_sub hm_perm hm_B
  have hsub_eq : mSeq k + γ.length - γ.length = mSeq k := Nat.add_sub_cancel _ _
  have htend := tendsto_ietTotalLength_rauzyVeechLenIter_zero hπ_irred hd hind
  have hcenters := (hγ_spec hind htend (Nat.le_add_left _ _) (by rwa [hsub_eq])
    (by rwa [hsub_eq]) hn_good.1 (fun α ↦ by rw [rvCenter_def, hn_perm]; exact hn_good.2 α)).2
  exact ⟨Nat.le_add_left _ _, hn_perm, hn_S, by rwa [hsub_eq], hcenters⟩

private lemma rvSimplexLebesgue_rvProjAction_image_pos {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) (γ : List Bool)
    {A : Set (𝒜 → ℝ)} (hA : MeasurableSet A) (hA_sub : A ⊆ rvSimplex 𝒜)
    (hA_pos : 0 < rvSimplexLebesgue 𝒜 A) :
    MeasurableSet (rvProjAction (rvPathMatReal γ π) '' (A ∩ goodCenterTarget π)) ∧
      0 < rvSimplexLebesgue 𝒜 (rvProjAction (rvPathMatReal γ π) '' (A ∩ goodCenterTarget π)) := by
  classical
  have hA'_meas : MeasurableSet (A ∩ goodCenterTarget π) :=
    hA.inter (isOpen_goodCenterTarget π).measurableSet
  have hA'_sub : A ∩ goodCenterTarget π ⊆ rvSimplex 𝒜 := inter_subset_left.trans hA_sub
  have hA'_leb_pos : 0 < rvSimplexLebesgue 𝒜 (A ∩ goodCenterTarget π) := by
    have hdiff0 : rvSimplexLebesgue 𝒜 (A \ (A ∩ goodCenterTarget π)) = 0 :=
      measure_mono_null (fun x hx ↦ fun hg ↦ hx.2 ⟨hx.1, hg⟩)
        (rvSimplexLebesgue_compl_goodCenterTarget_eq_zero π hd)
    have hle : rvSimplexLebesgue 𝒜 A ≤
        rvSimplexLebesgue 𝒜 (A ∩ goodCenterTarget π) +
          rvSimplexLebesgue 𝒜 (A \ (A ∩ goodCenterTarget π)) :=
      (measure_mono fun x hx ↦ by
        by_cases hg : x ∈ goodCenterTarget π
        · exact Or.inl ⟨hx, hg⟩
        · exact Or.inr ⟨hx, fun h ↦ hg h.2⟩).trans (measure_union_le _ _)
    rw [hdiff0, add_zero] at hle
    exact hA_pos.trans_le hle
  have hA'_sim_pos : 0 < rvSimplexMeasure 𝒜 (A ∩ goodCenterTarget π) :=
    pos_iff_ne_zero.mpr fun h0 ↦ hA'_leb_pos.ne' (rvSimplexLebesgue_ac_rvSimplexMeasure h0)
  have hdet : |(rvPathMatReal γ π).det| = 1 := by rw [det_rvPathMatReal hπ hd γ, abs_one]
  obtain ⟨hB_meas, hB_eq⟩ := rvSimplexMeasure_projAction_image
    (rvPathMatReal_entry_nonneg γ π) hdet hA'_meas hA'_sub
  have hB_sim_pos : 0 < rvSimplexMeasure 𝒜
      (rvProjAction (rvPathMatReal γ π) '' (A ∩ goodCenterTarget π)) := by
    rw [hB_eq, pos_iff_ne_zero]
    intro hzero
    have hf_meas : Measurable fun x : 𝒜 → ℝ ↦
        ENNReal.ofReal (((ietTotalLength (rvPathMatReal γ π *ᵥ x)) ^ Fintype.card 𝒜)⁻¹) := by
      have htot : Continuous fun x : 𝒜 → ℝ ↦ ietTotalLength (rvPathMatReal γ π *ᵥ x) := by
        have h1 : Continuous (ietTotalLength (𝒜 := 𝒜)) := by
          have heq : (ietTotalLength (𝒜 := 𝒜)) = fun v ↦ ∑ β : 𝒜, v β :=
            funext fun v ↦ ietTotalLength_apply v
          rw [heq]; fun_prop
        exact h1.comp (Matrix.toLin' (rvPathMatReal γ π)).continuous_of_finiteDimensional
      exact ENNReal.continuous_ofReal.measurable.comp ((htot.measurable.pow_const _).inv)
    have hae0 := (lintegral_eq_zero_iff hf_meas).mp hzero
    have hnull : (rvSimplexMeasure 𝒜).restrict (A ∩ goodCenterTarget π)
        (A ∩ goodCenterTarget π) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae0)
      have hMx_pos : IsPosLengthVec (rvPathMatReal γ π *ᵥ x) :=
        (rvIter_of_mulVec_rvPathMat hπ hd γ (hA'_sub hx).1).1
      have htot_pos : 0 < ietTotalLength (rvPathMatReal γ π *ᵥ x) :=
        ietTotalLength_pos_of_pos hMx_pos
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [Measure.restrict_apply_self] at hnull
    exact hA'_sim_pos.ne' hnull
  refine ⟨hB_meas, pos_iff_ne_zero.mpr fun h0 ↦
    hB_sim_pos.ne' (rvSimplexMeasure_ac_rvSimplexLebesgue h0)⟩

private lemma exists_open_pullback_rvProjAction {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hd : 2 ≤ Fintype.card 𝒜) (γ : List Bool) {U : Set (𝒜 → ℝ)} (hU : IsOpen U)
    (hne : (U ∩ rvSimplex 𝒜).Nonempty) :
    ∃ V : Set (𝒜 → ℝ), IsOpen V ∧ (V ∩ rvSimplex 𝒜).Nonempty ∧
      V ∩ rvSimplex 𝒜 ⊆
        rvProjAction (rvPathMatReal γ π) '' ((U ∩ rvSimplex 𝒜) ∩ goodCenterTarget π) := by
  classical
  let U' : Set (𝒜 → ℝ) := U ∩ goodCenterTarget π
  have hU'_open : IsOpen U' := hU.inter (isOpen_goodCenterTarget π)
  have hU'_ne : (U' ∩ rvSimplex 𝒜).Nonempty := by
    have hpos : 0 < rvSimplexLebesgue 𝒜 U := rvSimplexLebesgue_pos_of_open_inter hU hne
    have hcompl0 : rvSimplexLebesgue 𝒜 (rvSimplex 𝒜)ᶜ = 0 :=
      rvSimplexLebesgue_ac_rvSimplexMeasure rvSimplexMeasure_compl_rvSimplex
    have hgood0 : rvSimplexLebesgue 𝒜 (goodCenterTarget π)ᶜ = 0 :=
      rvSimplexLebesgue_compl_goodCenterTarget_eq_zero π hd
    have hsub : U ⊆ (U' ∩ rvSimplex 𝒜) ∪ ((goodCenterTarget π)ᶜ ∪ (rvSimplex 𝒜)ᶜ) := by
      intro x hx
      by_cases hg : x ∈ goodCenterTarget π
      · by_cases hs : x ∈ rvSimplex 𝒜
        · exact Or.inl ⟨⟨hx, hg⟩, hs⟩
        · exact Or.inr (Or.inr hs)
      · exact Or.inr (Or.inl hg)
    have hle : rvSimplexLebesgue 𝒜 U ≤ rvSimplexLebesgue 𝒜 (U' ∩ rvSimplex 𝒜) +
        (rvSimplexLebesgue 𝒜 (goodCenterTarget π)ᶜ + rvSimplexLebesgue 𝒜 (rvSimplex 𝒜)ᶜ) :=
      (measure_mono hsub).trans
        ((measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _))
    rw [hgood0, hcompl0, add_zero, add_zero] at hle
    exact nonempty_of_measure_ne_zero (hpos.trans_le hle).ne'
  let invLin : (𝒜 → ℝ) → (𝒜 → ℝ) := fun y ↦ rvPathMatRealInv γ π *ᵥ y
  have hcont_inv : Continuous invLin :=
    (Matrix.toLin' (rvPathMatRealInv γ π)).continuous_of_finiteDimensional
  have hcont_tot : Continuous (ietTotalLength (𝒜 := 𝒜)) := by
    have heq : (ietTotalLength (𝒜 := 𝒜)) = fun v ↦ ∑ β : 𝒜, v β :=
      funext fun v ↦ ietTotalLength_apply v
    rw [heq]; fun_prop
  have hcontOn_proj : ContinuousOn (rvProj (𝒜 := 𝒜)) {z : 𝒜 → ℝ | IsPosLengthVec z} := by
    have hproj_eq : (rvProj (𝒜 := 𝒜)) = fun z ↦ (ietTotalLength z)⁻¹ • z :=
      funext fun z ↦ rvProj_def z
    rw [hproj_eq]
    exact (hcont_tot.continuousOn.inv₀ fun z hz ↦
      (ietTotalLength_pos_of_pos hz).ne').smul continuousOn_id
  let W : Set (𝒜 → ℝ) := {z : 𝒜 → ℝ | IsPosLengthVec z} ∩ rvProj ⁻¹' U'
  have hV_open : IsOpen (invLin ⁻¹' W) :=
    (hcontOn_proj.isOpen_inter_preimage isOpen_posLengthSet hU'_open).preimage hcont_inv
  obtain ⟨v₀, ⟨hv₀U, hv₀g⟩, hv₀Δ⟩ := hU'_ne
  have hMv₀_pos : IsPosLengthVec (rvPathMatReal γ π *ᵥ v₀) :=
    (rvIter_of_mulVec_rvPathMat hπ hd γ hv₀Δ.1).1
  have hMv₀_tot : 0 < ietTotalLength (rvPathMatReal γ π *ᵥ v₀) :=
    ietTotalLength_pos_of_pos hMv₀_pos
  have hV_ne : (invLin ⁻¹' W ∩ rvSimplex 𝒜).Nonempty := by
    refine ⟨rvProjAction (rvPathMatReal γ π) v₀, ?_, rvProj_mem_rvSimplex hMv₀_pos⟩
    have hinv_eq : invLin (rvProjAction (rvPathMatReal γ π) v₀) =
        (ietTotalLength (rvPathMatReal γ π *ᵥ v₀))⁻¹ • v₀ := by
      dsimp only [invLin]
      rw [rvProjAction_def, rvProj_def, Matrix.mulVec_smul, rvPathMatRealInv_mulVec hπ hd γ v₀]
    change invLin (rvProjAction (rvPathMatReal γ π) v₀) ∈ W
    rw [hinv_eq]
    refine ⟨fun α ↦ mul_pos (inv_pos.mpr hMv₀_tot) (hv₀Δ.1 α), ?_⟩
    change rvProj ((ietTotalLength (rvPathMatReal γ π *ᵥ v₀))⁻¹ • v₀) ∈ U'
    rw [rvProj_smul (inv_pos.mpr hMv₀_tot), rvProj_eq_self hv₀Δ]
    exact ⟨hv₀U, hv₀g⟩
  refine ⟨invLin ⁻¹' W, hV_open, hV_ne, ?_⟩
  rintro y ⟨hyV, hyΔ⟩
  have hz_pos : IsPosLengthVec (invLin y) := hyV.1
  have hzt_pos : 0 < ietTotalLength (invLin y) := ietTotalLength_pos_of_pos hz_pos
  refine ⟨rvProj (invLin y), ⟨⟨hyV.2.1, rvProj_mem_rvSimplex hz_pos⟩, hyV.2.2⟩, ?_⟩
  rw [rvProjAction_def, rvProj_def (invLin y), Matrix.mulVec_smul,
    rvProj_smul (inv_pos.mpr hzt_pos)]
  have hmul : rvPathMatReal γ π *ᵥ invLin y = y := by
    dsimp only [invLin]
    rw [Matrix.mulVec_mulVec, rvPathMatReal_mul_inv hπ hd γ, Matrix.one_mulVec]
  rw [hmul, rvProj_eq_self hyΔ]

omit [Nonempty 𝒜] in
private lemma ae_rvSimplexLebesgue_of_ae_volume_posLength {S : Set (𝒜 → ℝ)}
    (hS : MeasurableSet S) (hscale : ∀ x : 𝒜 → ℝ, IsPosLengthVec x → (rvProj x ∈ S ↔ x ∈ S))
    (hae : ∀ᵐ x ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}), x ∈ S) :
    ∀ᵐ ℓ ∂(rvSimplexLebesgue 𝒜), ℓ ∈ S := by
  rw [ae_iff]
  change rvSimplexLebesgue 𝒜 Sᶜ = 0
  rw [rvSimplexLebesgue_def, Measure.map_apply measurable_rvProj hS.compl,
    Measure.restrict_apply (measurable_rvProj hS.compl)]
  have hsub : rvProj ⁻¹' Sᶜ ∩ {x : 𝒜 → ℝ | IsPosLengthVec x ∧ ietTotalLength x < 1} ⊆
      Sᶜ ∩ {x : 𝒜 → ℝ | IsPosLengthVec x} := by
    rintro x ⟨hxS, hpos, _⟩
    exact ⟨fun h ↦ hxS ((hscale x hpos).mpr h), hpos⟩
  have hzero : volume (Sᶜ ∩ {x : 𝒜 → ℝ | IsPosLengthVec x}) = 0 := by
    rw [← Measure.restrict_apply hS.compl]
    exact ae_iff.mp hae
  exact measure_mono_null hsub hzero

private lemma ae_rvSimplexLebesgue_isInfinitelyRauzyInducible {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜) :
    ∀ᵐ ℓ ∂(rvSimplexLebesgue 𝒜), IsInfinitelyRauzyInducible π ℓ := by
  obtain ⟨H, _, hH_vol, hH_sub⟩ := exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ hd
  let B : Set (𝒜 → ℝ) := ⋃ i : ℕ, (H i : Set (𝒜 → ℝ))
  let S : Set (𝒜 → ℝ) := Bᶜ ∩ {x : 𝒜 → ℝ | IsPosLengthVec x}
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun i ↦ (Submodule.isClosed_of_finiteDimensional (H i)).measurableSet
  have hS_meas : MeasurableSet S := hB_meas.compl.inter measurableSet_posLengthSet
  have hscale : ∀ x : 𝒜 → ℝ, IsPosLengthVec x → (rvProj x ∈ S ↔ x ∈ S) := fun x hx ↦ by
    have htot_ne : ietTotalLength x ≠ 0 := (ietTotalLength_pos_of_pos hx).ne'
    have hx_eq : x = ietTotalLength x • rvProj x := by rw [rvProj_def, smul_inv_smul₀ htot_ne]
    refine ⟨fun ⟨hnotB, _⟩ ↦ ⟨fun hxB ↦ hnotB ?_, hx⟩,
      fun ⟨hnotB, _⟩ ↦ ⟨fun hpB ↦ hnotB ?_, (rvProj_mem_rvSimplex hx).1⟩⟩
    · rw [mem_iUnion] at hxB ⊢; obtain ⟨i, hi⟩ := hxB
      exact ⟨i, by rw [rvProj_def]; exact (H i).smul_mem _ hi⟩
    · rw [mem_iUnion] at hpB ⊢; obtain ⟨i, hi⟩ := hpB
      exact ⟨i, by rw [hx_eq]; exact (H i).smul_mem _ hi⟩
  have hae_vol : ∀ᵐ x ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}), x ∈ S := by
    have hnotB : ∀ᵐ x ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}), x ∉ B := by
      rw [ae_iff]
      have heq : {x : 𝒜 → ℝ | ¬ x ∉ B} = B := by ext x; simp
      rw [heq, Measure.restrict_apply hB_meas]
      exact measure_mono_null inter_subset_left hH_vol
    filter_upwards [hnotB, ae_restrict_mem measurableSet_posLengthSet] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  filter_upwards [ae_rvSimplexLebesgue_of_ae_volume_posLength hS_meas hscale hae_vol]
    with ℓ ⟨h1, h2⟩
  by_contra hnot
  exact h1 (hH_sub ⟨h2, hnot⟩)

private lemma ae_rvSimplexLebesgue_frequently_mem {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {B : Set (𝒜 → ℝ)} (hB : MeasurableSet B) (hB_pos : 0 < rvSimplexLebesgue 𝒜 B) :
    ∀ᵐ ℓ ∂(rvSimplexLebesgue 𝒜),
      {m : ℕ | rauzyVeechPermIter m π ℓ = π ∧ rvProj (rauzyVeechLenIter m π ℓ) ∈ B}.Infinite := by
  let S : Set (𝒜 → ℝ) := {x : 𝒜 → ℝ |
    {m : ℕ | rvNormStep^[m] (π, rvProj x) ∈ ({π} : Set (PermPair 𝒜)) ×ˢ B}.Infinite}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ N : ℕ, ⋃ m ≥ N,
        (fun x : 𝒜 → ℝ ↦ rvNormStep^[m] (π, rvProj x)) ⁻¹'
          (({π} : Set (PermPair 𝒜)) ×ˢ B) := by
      ext x
      simp only [S, mem_ofPred_eq, Set.infinite_iff_exists_gt, mem_iInter, mem_iUnion,
        mem_preimage]
      exact ⟨fun h N ↦ by obtain ⟨m, hm, hgt⟩ := h N; exact ⟨m, hgt.le, hm⟩,
        fun h N ↦ by obtain ⟨m, hge, hm⟩ := h (N + 1); exact ⟨m, hm, by omega⟩⟩
    rw [heq]
    refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact ((measurable_rvNormStep.iterate m).comp (measurable_const.prodMk measurable_rvProj))
      ((MeasurableSet.singleton π).prod hB)
  have hscale : ∀ x : 𝒜 → ℝ, IsPosLengthVec x → (rvProj x ∈ S ↔ x ∈ S) := fun x hx ↦ by
    simp only [S, mem_ofPred_eq, rvProj_eq_self (rvProj_mem_rvSimplex hx)]
  have hae_vol : ∀ᵐ x ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}), x ∈ S := by
    filter_upwards [ae_frequently_mem_rvNormStep_of_rvSimplexLebesgue hπ hd
        (mem_rauzyClass_self π) hB hB_pos, ae_isInfinitelyRauzyInducible hπ hd] with x hx_inf hx_ind
    refine hx_inf.mono fun m hm ↦ ?_
    change rvNormStep^[m] (π, rvProj x) ∈ ({π} : Set (PermPair 𝒜)) ×ˢ B
    rw [rvNormStep_iterate_of_isInfinitelyRauzyInducible hπ hd hx_ind m]
    exact ⟨hm.1, hm.2⟩
  filter_upwards [ae_rvSimplexLebesgue_of_ae_volume_posLength hS_meas hscale hae_vol,
    ae_rvSimplexLebesgue_isInfinitelyRauzyInducible hπ hd] with ℓ hℓ_inf hℓ_ind
  refine hℓ_inf.mono fun m hm ↦ ?_
  change rauzyVeechPermIter m π ℓ = π ∧ rvProj (rauzyVeechLenIter m π ℓ) ∈ B
  rw [mem_ofPred_eq, rvNormStep_iterate_of_isInfinitelyRauzyInducible hπ hd hℓ_ind m] at hm
  exact ⟨hm.1, hm.2⟩

/-- Per-target measurable renormalization theorem for subinterval center positions on the positive
length cone `volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}`. -/
theorem ae_exists_positions_of_centers_of_pos_measure_posLength {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {A : Set (𝒜 → ℝ)} (hA : MeasurableSet A) (hA_sub : A ⊆ rvSimplex 𝒜)
    (hA_pos : 0 < rvSimplexLebesgue 𝒜 A) :
    ∃ γ : List Bool,
      fvPathPerm γ π = π ∧
      IsPositiveRauzyPath π γ ∧
      ∀ᵐ ℓ ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}),
        IsInfinitelyRauzyInducible π ℓ ∧
        ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k : ℕ,
          γ.length ≤ n k ∧
          rauzyVeechPermIter (n k) π ℓ = π ∧
          rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ A ∧
          rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
            (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ ∧
          rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) =
            Set.range (rvCenter (n k) π ℓ) ∪
              {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2} := by
  have hπ_irred := hπ.isIrreduciblePermPair hd
  obtain ⟨γ, hγ_perm, hγ_pos, hγ_spec⟩ := exists_positive_symmetric_rauzyLoop hπ hd
  obtain ⟨hB_meas, hB_pos⟩ :=
    rvSimplexLebesgue_rvProjAction_image_pos hπ_irred hd γ hA hA_sub hA_pos
  refine ⟨γ, hγ_perm, hγ_pos, ?_⟩
  filter_upwards [ae_isInfinitelyRauzyInducible hπ_irred hd,
    ae_frequently_mem_rvNormStep_of_rvSimplexLebesgue hπ_irred hd (mem_rauzyClass_self π) hB_meas
      hB_pos] with ℓ hind hinf
  exact ⟨hind, strictMono_centers_of_infinite_visits hπ hd hγ_perm hγ_spec hind hA_sub hinf⟩

/-- Per-target measurable renormalization theorem for subinterval center positions on
`rvSimplexLebesgue 𝒜`. -/
theorem ae_exists_positions_of_centers_of_pos_measure {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {A : Set (𝒜 → ℝ)} (hA : MeasurableSet A) (hA_sub : A ⊆ rvSimplex 𝒜)
    (hA_pos : 0 < rvSimplexLebesgue 𝒜 A) :
    ∃ γ : List Bool,
      fvPathPerm γ π = π ∧
      IsPositiveRauzyPath π γ ∧
      ∀ᵐ ℓ ∂(rvSimplexLebesgue 𝒜),
        IsInfinitelyRauzyInducible π ℓ ∧
        ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k : ℕ,
          γ.length ≤ n k ∧
          rauzyVeechPermIter (n k) π ℓ = π ∧
          rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ A ∧
          rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
            (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ ∧
          rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) =
            Set.range (rvCenter (n k) π ℓ) ∪
              {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2} := by
  have hπ_irred := hπ.isIrreduciblePermPair hd
  obtain ⟨γ, hγ_perm, hγ_pos, hγ_spec⟩ := exists_positive_symmetric_rauzyLoop hπ hd
  obtain ⟨hB_meas, hB_pos⟩ :=
    rvSimplexLebesgue_rvProjAction_image_pos hπ_irred hd γ hA hA_sub hA_pos
  refine ⟨γ, hγ_perm, hγ_pos, ?_⟩
  filter_upwards [ae_rvSimplexLebesgue_isInfinitelyRauzyInducible hπ_irred hd,
    ae_rvSimplexLebesgue_frequently_mem hπ_irred hd hB_meas hB_pos] with ℓ hind hinf
  exact ⟨hind, strictMono_centers_of_infinite_visits hπ hd hγ_perm hγ_spec hind hA_sub hinf⟩

/-- Simultaneous open-target renormalization theorem for subinterval center positions on the
positive length cone `volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}`. -/
theorem ae_forall_open_exists_positions_of_centers_posLength {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜) :
    ∃ γ : List Bool,
      fvPathPerm γ π = π ∧
      IsPositiveRauzyPath π γ ∧
      ∀ᵐ ℓ ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}),
        IsInfinitelyRauzyInducible π ℓ ∧
        ∀ U : Set (𝒜 → ℝ), IsOpen U → (U ∩ rvSimplex 𝒜).Nonempty →
          ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k : ℕ,
            γ.length ≤ n k ∧
            rauzyVeechPermIter (n k) π ℓ = π ∧
            rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ U ∩ rvSimplex 𝒜 ∧
            rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
              (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ ∧
            rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) =
              Set.range (rvCenter (n k) π ℓ) ∪
                {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2} := by
  have hπ_irred := hπ.isIrreduciblePermPair hd
  obtain ⟨γ, hγ_perm, hγ_pos, hγ_spec⟩ := exists_positive_symmetric_rauzyLoop hπ hd
  refine ⟨γ, hγ_perm, hγ_pos, ?_⟩
  filter_upwards [ae_isInfinitelyRauzyInducible hπ_irred hd,
    ae_forall_open_frequently_mem_rvNormStep hπ_irred hd] with ℓ hind hall
  refine ⟨hind, fun U hU hne ↦ ?_⟩
  obtain ⟨V, hV_open, hV_ne, hV_sub⟩ := exists_open_pullback_rvProjAction hπ_irred hd γ hU hne
  have hinf : {m : ℕ | rauzyVeechPermIter m π ℓ = π ∧
      rvProj (rauzyVeechLenIter m π ℓ) ∈
        rvProjAction (rvPathMatReal γ π) '' (U ∩ rvSimplex 𝒜 ∩ goodCenterTarget π)}.Infinite :=
    (hall π (mem_rauzyClass_self π) V hV_open hV_ne).mono fun m hm ↦ by
      dsimp only [mem_ofPred_eq] at hm ⊢
      exact ⟨hm.1, hV_sub ⟨hm.2, rvProj_mem_rvSimplex (hind.isPosLengthVec hπ_irred hd m)⟩⟩
  exact strictMono_centers_of_infinite_visits hπ hd hγ_perm hγ_spec hind inter_subset_right hinf

/-- Simultaneous open-target renormalization theorem for subinterval center positions on
`rvSimplexLebesgue 𝒜`. -/
theorem ae_forall_open_exists_positions_of_centers {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜) :
    ∃ γ : List Bool,
      fvPathPerm γ π = π ∧
      IsPositiveRauzyPath π γ ∧
      ∀ᵐ ℓ ∂(rvSimplexLebesgue 𝒜),
        IsInfinitelyRauzyInducible π ℓ ∧
        ∀ U : Set (𝒜 → ℝ), IsOpen U → (U ∩ rvSimplex 𝒜).Nonempty →
          ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k : ℕ,
            γ.length ≤ n k ∧
            rauzyVeechPermIter (n k) π ℓ = π ∧
            rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ U ∩ rvSimplex 𝒜 ∧
            rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
              (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ ∧
            rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {ietTotalLength ℓ / 2}) =
              Set.range (rvCenter (n k) π ℓ) ∪
                {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2} := by
  have hπ_irred := hπ.isIrreduciblePermPair hd
  obtain ⟨γ, hγ_perm, hγ_pos, hγ_spec⟩ := exists_positive_symmetric_rauzyLoop hπ hd
  let ℬ := TopologicalSpace.countableBasis (𝒜 → ℝ)
  have hbasis : ∀ U ∈ ℬ, ∀ᵐ ℓ ∂(rvSimplexLebesgue 𝒜),
      (U ∩ rvSimplex 𝒜).Nonempty →
        {m : ℕ | rauzyVeechPermIter m π ℓ = π ∧
          rvProj (rauzyVeechLenIter m π ℓ) ∈ U}.Infinite := by
    intro U hU
    by_cases hne : (U ∩ rvSimplex 𝒜).Nonempty
    · have hUo : IsOpen U := TopologicalSpace.isOpen_of_mem_countableBasis hU
      exact (ae_rvSimplexLebesgue_frequently_mem hπ_irred hd hUo.measurableSet
        (rvSimplexLebesgue_pos_of_open_inter hUo hne)).mono fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ hne' ↦ absurd hne' hne
  have hae_all : ∀ᵐ ℓ ∂(rvSimplexLebesgue 𝒜),
      ∀ U ∈ ℬ, (U ∩ rvSimplex 𝒜).Nonempty →
        {m : ℕ | rauzyVeechPermIter m π ℓ = π ∧
          rvProj (rauzyVeechLenIter m π ℓ) ∈ U}.Infinite :=
    (ae_ball_iff (TopologicalSpace.countable_countableBasis (𝒜 → ℝ))).mpr hbasis
  refine ⟨γ, hγ_perm, hγ_pos, ?_⟩
  filter_upwards [ae_rvSimplexLebesgue_isInfinitelyRauzyInducible hπ_irred hd, hae_all]
    with ℓ hind hall
  refine ⟨hind, fun U hU hne ↦ ?_⟩
  obtain ⟨V, hV_open, ⟨y, hyV, hyΔ⟩, hV_sub⟩ :=
    exists_open_pullback_rvProjAction hπ_irred hd γ hU hne
  obtain ⟨W, hW_mem, hyW, hWV⟩ :=
    (TopologicalSpace.isBasis_countableBasis (𝒜 → ℝ)).mem_nhds_iff.mp (hV_open.mem_nhds hyV)
  have hinf : {m : ℕ | rauzyVeechPermIter m π ℓ = π ∧
      rvProj (rauzyVeechLenIter m π ℓ) ∈
        rvProjAction (rvPathMatReal γ π) '' (U ∩ rvSimplex 𝒜 ∩ goodCenterTarget π)}.Infinite :=
    (hall W hW_mem ⟨y, hyW, hyΔ⟩).mono fun m hm ↦ by
      dsimp only [mem_ofPred_eq] at hm ⊢
      exact ⟨hm.1, hV_sub ⟨hWV hm.2, rvProj_mem_rvSimplex (hind.isPosLengthVec hπ_irred hd m)⟩⟩
  exact strictMono_centers_of_infinite_visits hπ hd hγ_perm hγ_spec hind inter_subset_right hinf

end ErgodicRenormalization

end Papers.arxiv_2304_01868
