module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qu Luo, Zilong Liu, Gaojie Chen, Pei Xiao,
   "Enhancing Signal Space Diversity for SCMA Over Rayleigh Fading Channels", arXiv:2308.13330
   (v1), https://arxiv.org/abs/2308.13330v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13330.CodebookDesign
public import Papers.arxiv_2308_13330.MutualInfoLower
public import Papers.arxiv_2308_13330.PairwiseError

/-!
# System Diversity Order, P-CB Design Metrics, and High-SNR AMI/PEP Asymptotics

This module completes the diversity, codebook-metric, and high-SNR asymptotic analysis of
`arXiv:2308.13330v1`:

1. **System diversity order and coding gain (`Section III-B`, `main.tex:674`)**:
   `systemDiversityOrder`, `cscmaPairActiveCoords`, `cscmaPairDiversityOrder`,
   `cscmaSystemDiversityOrder`, `systemCodingGain`, and SSD-SCMA vs. C-SCMA comparisons.
2. **Lemma 3 (`Section III-B`, `main.tex:685`)**:
   Single-user error reduction, universal bounds `systemDiversityOrder_le_two_mul_N` and
   `cscmaSystemDiversityOrder_le_N`, attainment criteria, and the overloaded full-diversity
   witness `fullDiversityWitness N` for every `N ≥ 1`.
3. **P-CB design metrics (`Section IV-B`, Eqs. (23)–(29))**:
   Single-user DO `userPairDiversityOrder` and `userDiversityOrder` (including Appendix A
   `amiCB1Codebook`), product distance `userPairProdDist`, MMPD `userMmpd` and `systemMmpd`,
   minimum active distance `minPairElemDist`, mother-constellation MPD `mcMpd` with phase-rotation
   invariance `mcMpd_phaseRotMatrix`, and Rayleigh labeling metric `labelingCostPep`.
4. **High-SNR AMI/PEP asymptotics (`Section IV-C`, Eq. (30), Remark 4)**:
   Dominant-term bound `amiLowerBoundGamma_prod_div_le_sum`, exact `N_0 → 0⁺` scaling of
   `amiLBOffDiagSum` and `cscmaAmiLBOffDiagSum`, and high-SNR AMI comparison theorems.
-/

public section

noncomputable section

open Filter Real Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2308_13330

/-! ### 1. System Diversity Order, C-SCMA Diversity Order, and System Coding Gain -/

section SystemDiversity

variable {K J N M : ℕ}

/-- System diversity order `G_d = min_{w ≠ ŵ} G_d(w → ŵ)` of an SSD-SCMA codebook
(`Section III-B`, `main.tex:674`), defined as `0` when the message space has `< 2` elements. -/
def ScmaCodebookSystem.systemDiversityOrder (S : ScmaCodebookSystem K J N M) : ℕ :=
  if h : (Finset.univ : Finset (Fin J → Fin M)).offDiag.Nonempty then
    (Finset.univ : Finset (Fin J → Fin M)).offDiag.inf' h fun q ↦ S.pairDiversityOrder q.1 q.2
  else 0

/-- Definitional unfolding of `ScmaCodebookSystem.systemDiversityOrder`. -/
theorem ScmaCodebookSystem.systemDiversityOrder_def (S : ScmaCodebookSystem K J N M) :
    S.systemDiversityOrder =
      if h : (Finset.univ : Finset (Fin J → Fin M)).offDiag.Nonempty then
        (Finset.univ : Finset (Fin J → Fin M)).offDiag.inf' h fun q ↦ S.pairDiversityOrder q.1 q.2
      else 0 := by rfl

/-- System diversity order is bounded above by every off-diagonal pairwise diversity order. -/
theorem ScmaCodebookSystem.systemDiversityOrder_le_pairDiversityOrder
    (S : ScmaCodebookSystem K J N M) {m mHat : Fin J → Fin M} (hne : m ≠ mHat) :
    S.systemDiversityOrder ≤ S.pairDiversityOrder m mHat := by
  have hmem : (m, mHat) ∈ (Finset.univ : Finset (Fin J → Fin M)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
  have hneSet : (Finset.univ : Finset (Fin J → Fin M)).offDiag.Nonempty := ⟨(m, mHat), hmem⟩
  rw [systemDiversityOrder_def]
  simp only [hneSet, ↓reduceDIte]
  exact Finset.inf'_le (fun q : (Fin J → Fin M) × (Fin J → Fin M) ↦ S.pairDiversityOrder q.1 q.2)
    hmem

/-- Active complex resource support for conventional SCMA (C-SCMA) between `m` and `mHat`. -/
def ScmaCodebookSystem.cscmaPairActiveCoords (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ S.superimposedComplex m k ≠ S.superimposedComplex mHat k

/-- Definitional unfolding of `ScmaCodebookSystem.cscmaPairActiveCoords`. -/
theorem ScmaCodebookSystem.cscmaPairActiveCoords_def (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    S.cscmaPairActiveCoords m mHat =
      Finset.univ.filter fun k ↦ S.superimposedComplex m k ≠ S.superimposedComplex mHat k := by rfl

/-- Membership characterization for `ScmaCodebookSystem.cscmaPairActiveCoords`. -/
@[simp]
theorem ScmaCodebookSystem.mem_cscmaPairActiveCoords (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) (k : Fin K) :
    k ∈ S.cscmaPairActiveCoords m mHat ↔
      S.superimposedComplex m k ≠ S.superimposedComplex mHat k := by
  simp [cscmaPairActiveCoords_def]

/-- C-SCMA active complex support is symmetric in `m` and `mHat`. -/
theorem ScmaCodebookSystem.cscmaPairActiveCoords_comm (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    S.cscmaPairActiveCoords m mHat = S.cscmaPairActiveCoords mHat m := by
  ext k; simp [ne_comm]

/-- Pairwise diversity order of conventional SCMA (C-SCMA). -/
def ScmaCodebookSystem.cscmaPairDiversityOrder (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : ℕ :=
  (S.cscmaPairActiveCoords m mHat).card

/-- Definitional unfolding of `ScmaCodebookSystem.cscmaPairDiversityOrder`. -/
theorem ScmaCodebookSystem.cscmaPairDiversityOrder_def (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    S.cscmaPairDiversityOrder m mHat = (S.cscmaPairActiveCoords m mHat).card := by rfl

/-- C-SCMA pairwise diversity order is symmetric in `m` and `mHat`. -/
theorem ScmaCodebookSystem.cscmaPairDiversityOrder_comm (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    S.cscmaPairDiversityOrder m mHat = S.cscmaPairDiversityOrder mHat m := by
  simp only [cscmaPairDiversityOrder_def, S.cscmaPairActiveCoords_comm]

/-- System diversity order of conventional SCMA (C-SCMA) (or `0` when empty). -/
def ScmaCodebookSystem.cscmaSystemDiversityOrder (S : ScmaCodebookSystem K J N M) : ℕ :=
  if h : (Finset.univ : Finset (Fin J → Fin M)).offDiag.Nonempty then
    (Finset.univ : Finset (Fin J → Fin M)).offDiag.inf' h
      fun q ↦ S.cscmaPairDiversityOrder q.1 q.2
  else 0

/-- Definitional unfolding of `ScmaCodebookSystem.cscmaSystemDiversityOrder`. -/
theorem ScmaCodebookSystem.cscmaSystemDiversityOrder_def (S : ScmaCodebookSystem K J N M) :
    S.cscmaSystemDiversityOrder =
      if h : (Finset.univ : Finset (Fin J → Fin M)).offDiag.Nonempty then
        (Finset.univ : Finset (Fin J → Fin M)).offDiag.inf' h
          fun q ↦ S.cscmaPairDiversityOrder q.1 q.2
      else 0 := by rfl

/-- C-SCMA system diversity order is bounded above by every off-diagonal C-SCMA pairwise DO. -/
theorem ScmaCodebookSystem.cscmaSystemDiversityOrder_le_cscmaPairDiversityOrder
    (S : ScmaCodebookSystem K J N M) {m mHat : Fin J → Fin M} (hne : m ≠ mHat) :
    S.cscmaSystemDiversityOrder ≤ S.cscmaPairDiversityOrder m mHat := by
  have hmem : (m, mHat) ∈ (Finset.univ : Finset (Fin J → Fin M)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
  have hneSet : (Finset.univ : Finset (Fin J → Fin M)).offDiag.Nonempty := ⟨(m, mHat), hmem⟩
  rw [cscmaSystemDiversityOrder_def]
  simp only [hneSet, ↓reduceDIte]
  exact Finset.inf'_le
    (fun q : (Fin J → Fin M) × (Fin J → Fin M) ↦ S.cscmaPairDiversityOrder q.1 q.2) hmem

/-- System coding gain `G_c = min_{w ≠ ŵ, G_d(w → ŵ) = G_d} G_c(w → ŵ)` (`Section III-B`,
`main.tex:674`), defined as `0` when empty. -/
def ScmaCodebookSystem.systemCodingGain (S : ScmaCodebookSystem K J N M) : ℝ :=
  let dom := (Finset.univ : Finset (Fin J → Fin M)).offDiag.filter
    fun q ↦ S.pairDiversityOrder q.1 q.2 = S.systemDiversityOrder
  if h : dom.Nonempty then dom.inf' h fun q ↦ S.pairCodingGain q.1 q.2 else 0

/-- Definitional unfolding of `ScmaCodebookSystem.systemCodingGain`. -/
theorem ScmaCodebookSystem.systemCodingGain_def (S : ScmaCodebookSystem K J N M) :
    S.systemCodingGain =
      let dom := (Finset.univ : Finset (Fin J → Fin M)).offDiag.filter
        fun q ↦ S.pairDiversityOrder q.1 q.2 = S.systemDiversityOrder
      if h : dom.Nonempty then dom.inf' h fun q ↦ S.pairCodingGain q.1 q.2 else 0 := by rfl

/-- System coding gain is nonnegative. -/
theorem ScmaCodebookSystem.systemCodingGain_nonneg (S : ScmaCodebookSystem K J N M) :
    0 ≤ S.systemCodingGain := by
  rw [systemCodingGain_def]; dsimp only
  split_ifs with h
  · exact Finset.le_inf' h _ fun q _ ↦ S.pairCodingGain_nonneg q.1 q.2
  · exact le_rfl

/-- Projection of SSD-SCMA active I/Q coordinates onto `Fin K` equals C-SCMA active resources. -/
theorem ScmaCodebookSystem.image_fst_pairActiveCoords (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    (S.pairActiveCoords m mHat).image Prod.fst = S.cscmaPairActiveCoords m mHat := by
  ext k
  simp only [Finset.mem_image, mem_pairActiveCoords, pairElemDist_def, ne_eq, sq_eq_zero_iff,
    sub_eq_zero, Prod.exists, Bool.exists_bool, iqVec_apply, Bool.false_eq_true, ↓reduceIte,
    mem_cscmaPairActiveCoords]
  constructor
  · rintro ⟨a, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ heq <;> exact h (by rw [heq])
  · intro hne
    refine ⟨k, ?_⟩
    by_cases hre : (S.superimposedComplex m k).re = (S.superimposedComplex mHat k).re
    · right; exact ⟨fun him ↦ hne (Complex.ext hre him), rfl⟩
    · left; exact ⟨hre, rfl⟩

/-- C-SCMA pairwise diversity order never exceeds SSD-SCMA pairwise diversity order. -/
theorem ScmaCodebookSystem.cscmaPairDiversityOrder_le_pairDiversityOrder
    (S : ScmaCodebookSystem K J N M) (m mHat : Fin J → Fin M) :
    S.cscmaPairDiversityOrder m mHat ≤ S.pairDiversityOrder m mHat := by
  rw [cscmaPairDiversityOrder_def, pairDiversityOrder_def, ← S.image_fst_pairActiveCoords m mHat]
  exact Finset.card_image_le

/-- SSD-SCMA pairwise diversity order is at most twice C-SCMA pairwise diversity order. -/
theorem ScmaCodebookSystem.pairDiversityOrder_le_two_mul_cscmaPairDiversityOrder
    (S : ScmaCodebookSystem K J N M) (m mHat : Fin J → Fin M) :
    S.pairDiversityOrder m mHat ≤ 2 * S.cscmaPairDiversityOrder m mHat := by
  have hsub : S.pairActiveCoords m mHat ⊆ S.cscmaPairActiveCoords m mHat ×ˢ Finset.univ := by
    intro ⟨k, l⟩ hp
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ l⟩
    rw [← S.image_fst_pairActiveCoords m mHat]
    exact Finset.mem_image.mpr ⟨(k, l), hp, rfl⟩
  calc S.pairDiversityOrder m mHat
      = (S.pairActiveCoords m mHat).card := S.pairDiversityOrder_def m mHat
    _ ≤ (S.cscmaPairActiveCoords m mHat ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_le_card hsub
    _ = 2 * S.cscmaPairDiversityOrder m mHat := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, cscmaPairDiversityOrder_def,
          mul_comm]

/-- C-SCMA system diversity order never exceeds SSD-SCMA system diversity order. -/
theorem ScmaCodebookSystem.cscmaSystemDiversityOrder_le_systemDiversityOrder
    (S : ScmaCodebookSystem K J N M) :
    S.cscmaSystemDiversityOrder ≤ S.systemDiversityOrder := by
  rw [cscmaSystemDiversityOrder_def, systemDiversityOrder_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun q hq ↦
      (Finset.inf'_le (fun p : (Fin J → Fin M) × (Fin J → Fin M) ↦
        S.cscmaPairDiversityOrder p.1 p.2) hq).trans
        (S.cscmaPairDiversityOrder_le_pairDiversityOrder q.1 q.2)
  · exact le_rfl

/-- An injective codebook with at least two multiuser messages has positive system DO. -/
theorem ScmaCodebookSystem.systemDiversityOrder_pos_of_injective (S : ScmaCodebookSystem K J N M)
    (hJ : 1 ≤ J) (hM : 2 ≤ M) (hInj : Function.Injective S.iqVec) :
    0 < S.systemDiversityOrder := by
  let m₀ : Fin J → Fin M := fun _ ↦ ⟨0, by omega⟩
  let m₁ : Fin J → Fin M := Function.update m₀ ⟨0, hJ⟩ ⟨1, hM⟩
  have hne : m₀ ≠ m₁ := fun h ↦ by have h0 := congr_fun h ⟨0, hJ⟩; simp [m₀, m₁] at h0
  have hneSet : (Finset.univ : Finset (Fin J → Fin M)).offDiag.Nonempty :=
    ⟨(m₀, m₁), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩
  rw [systemDiversityOrder_def]
  simp only [hneSet, ↓reduceDIte, Finset.lt_inf'_iff hneSet]
  intro q hq
  have hvec : S.iqVec q.1 ≠ S.iqVec q.2 := fun h ↦ (Finset.mem_offDiag.mp hq).2.2 (hInj h)
  rcases Function.ne_iff.mp hvec with ⟨p, hp⟩
  rw [pairDiversityOrder_pos_iff]
  exact ⟨p, (S.mem_pairActiveCoords q.1 q.2 p).mpr
    (by rw [pairElemDist_def]; exact pow_ne_zero 2 (sub_ne_zero.mpr hp))⟩

end SystemDiversity

/-! ### 2. Lemma 3: Single-User Reduction, Upper Bounds, and Overloaded Attainment Witness -/

section Lemma3

variable {K J N M : ℕ}

/-- Updating a single user's message changes the superimposed complex symbol only by that user's
sparse codeword difference. -/
theorem ScmaCodebookSystem.superimposedComplex_sub_update (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin J → Fin M) (m₂ : Fin M) (k : Fin K) :
    S.superimposedComplex m k - S.superimposedComplex (Function.update m j m₂) k =
      S.sparseCodeword j (m j) k - S.sparseCodeword j m₂ k := by
  simp only [superimposedComplex_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Active I/Q coordinates of a single-user error event lie in `userResources j ×ˢ univ`. -/
theorem ScmaCodebookSystem.pairActiveCoords_update_subset (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin J → Fin M) (m₂ : Fin M) :
    S.pairActiveCoords m (Function.update m j m₂) ⊆ S.graph.userResources j ×ˢ Finset.univ := by
  intro ⟨k, l⟩ hp
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ l⟩
  by_contra hk
  have hdiff : S.superimposedComplex m k = S.superimposedComplex (Function.update m j m₂) k := by
    apply sub_eq_zero.mp
    rw [S.superimposedComplex_sub_update j m m₂ k,
      S.sparseCodeword_eq_zero_of_notMem (m j) hk, S.sparseCodeword_eq_zero_of_notMem m₂ hk,
      sub_self]
  exact ((S.mem_pairActiveCoords m (Function.update m j m₂) (k, l)).mp hp)
    (by rw [pairElemDist_def, iqVec_apply, iqVec_apply, hdiff, sub_self, sq, mul_zero])

/-- Active complex resources of a single-user error event lie inside `userResources j`. -/
theorem ScmaCodebookSystem.cscmaPairActiveCoords_update_subset (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin J → Fin M) (m₂ : Fin M) :
    S.cscmaPairActiveCoords m (Function.update m j m₂) ⊆ S.graph.userResources j := by
  intro k hk
  by_contra hnot
  have hdiff : S.superimposedComplex m k = S.superimposedComplex (Function.update m j m₂) k := by
    apply sub_eq_zero.mp
    rw [S.superimposedComplex_sub_update j m m₂ k,
      S.sparseCodeword_eq_zero_of_notMem (m j) hnot, S.sparseCodeword_eq_zero_of_notMem m₂ hnot,
      sub_self]
  exact ((S.mem_cscmaPairActiveCoords m (Function.update m j m₂) k).mp hk) hdiff

/-- Every single-user error event in SSD-SCMA has pairwise diversity order at most `2 * N`. -/
theorem ScmaCodebookSystem.pairDiversityOrder_update_le (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin J → Fin M) (m₂ : Fin M) :
    S.pairDiversityOrder m (Function.update m j m₂) ≤ 2 * N := by
  calc S.pairDiversityOrder m (Function.update m j m₂)
      = (S.pairActiveCoords m (Function.update m j m₂)).card :=
        S.pairDiversityOrder_def m (Function.update m j m₂)
    _ ≤ (S.graph.userResources j ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_le_card (S.pairActiveCoords_update_subset j m m₂)
    _ = 2 * N := by
        rw [Finset.card_product, S.graph.card_userResources, Finset.card_univ, Fintype.card_bool,
          mul_comm]

/-- Every single-user error event in C-SCMA has pairwise diversity order at most `N`. -/
theorem ScmaCodebookSystem.cscmaPairDiversityOrder_update_le (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin J → Fin M) (m₂ : Fin M) :
    S.cscmaPairDiversityOrder m (Function.update m j m₂) ≤ N := by
  calc S.cscmaPairDiversityOrder m (Function.update m j m₂)
      = (S.cscmaPairActiveCoords m (Function.update m j m₂)).card :=
        S.cscmaPairDiversityOrder_def m (Function.update m j m₂)
    _ ≤ (S.graph.userResources j).card :=
        Finset.card_le_card (S.cscmaPairActiveCoords_update_subset j m m₂)
    _ = N := S.graph.card_userResources j

/-- Lemma 3 (SSD-SCMA upper bound): any SSD-SCMA system with `1 ≤ J` and `2 ≤ M` satisfies
`systemDiversityOrder ≤ 2 * N`. -/
theorem ScmaCodebookSystem.systemDiversityOrder_le_two_mul_N (S : ScmaCodebookSystem K J N M)
    (hJ : 1 ≤ J) (hM : 2 ≤ M) : S.systemDiversityOrder ≤ 2 * N := by
  let j₀ : Fin J := ⟨0, hJ⟩
  let m : Fin J → Fin M := fun _ ↦ ⟨0, by omega⟩
  have hne : m ≠ Function.update m j₀ ⟨1, hM⟩ := fun h ↦ by
    have h0 := congr_fun h j₀; simp [m] at h0
  exact (S.systemDiversityOrder_le_pairDiversityOrder hne).trans
    (S.pairDiversityOrder_update_le j₀ m ⟨1, hM⟩)

/-- Lemma 3 (C-SCMA upper bound): any C-SCMA system with `1 ≤ J` and `2 ≤ M` satisfies
`cscmaSystemDiversityOrder ≤ N`. -/
theorem ScmaCodebookSystem.cscmaSystemDiversityOrder_le_N (S : ScmaCodebookSystem K J N M)
    (hJ : 1 ≤ J) (hM : 2 ≤ M) : S.cscmaSystemDiversityOrder ≤ N := by
  let j₀ : Fin J := ⟨0, hJ⟩
  let m : Fin J → Fin M := fun _ ↦ ⟨0, by omega⟩
  have hne : m ≠ Function.update m j₀ ⟨1, hM⟩ := fun h ↦ by
    have h0 := congr_fun h j₀; simp [m] at h0
  exact (S.cscmaSystemDiversityOrder_le_cscmaPairDiversityOrder hne).trans
    (S.cscmaPairDiversityOrder_update_le j₀ m ⟨1, hM⟩)

/-- General attainment criterion for full SSD-SCMA diversity order `2 * N`. -/
theorem ScmaCodebookSystem.systemDiversityOrder_eq_two_mul_N_of_ge (S : ScmaCodebookSystem K J N M)
    (hJ : 1 ≤ J) (hM : 2 ≤ M)
    (hge : ∀ m mHat : Fin J → Fin M, m ≠ mHat → 2 * N ≤ S.pairDiversityOrder m mHat) :
    S.systemDiversityOrder = 2 * N := by
  refine le_antisymm (S.systemDiversityOrder_le_two_mul_N hJ hM) ?_
  let j₀ : Fin J := ⟨0, hJ⟩
  let m₀ : Fin J → Fin M := fun _ ↦ ⟨0, by omega⟩
  have hne : m₀ ≠ Function.update m₀ j₀ ⟨1, hM⟩ := fun h ↦ by
    have h0 := congr_fun h j₀; simp [m₀] at h0
  have hneSet : (Finset.univ : Finset (Fin J → Fin M)).offDiag.Nonempty :=
    ⟨(m₀, Function.update m₀ j₀ ⟨1, hM⟩),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩
  rw [systemDiversityOrder_def]
  simp only [hneSet, ↓reduceDIte]
  exact Finset.le_inf' hneSet _ fun q hq ↦ hge q.1 q.2 (Finset.mem_offDiag.mp hq).2.2

/-- General attainment criterion for full C-SCMA diversity order `N`. -/
theorem ScmaCodebookSystem.cscmaSystemDiversityOrder_eq_N_of_ge (S : ScmaCodebookSystem K J N M)
    (hJ : 1 ≤ J) (hM : 2 ≤ M)
    (hge : ∀ m mHat : Fin J → Fin M, m ≠ mHat → N ≤ S.cscmaPairDiversityOrder m mHat) :
    S.cscmaSystemDiversityOrder = N := by
  refine le_antisymm (S.cscmaSystemDiversityOrder_le_N hJ hM) ?_
  let j₀ : Fin J := ⟨0, hJ⟩
  let m₀ : Fin J → Fin M := fun _ ↦ ⟨0, by omega⟩
  have hne : m₀ ≠ Function.update m₀ j₀ ⟨1, hM⟩ := fun h ↦ by
    have h0 := congr_fun h j₀; simp [m₀] at h0
  have hneSet : (Finset.univ : Finset (Fin J → Fin M)).offDiag.Nonempty :=
    ⟨(m₀, Function.update m₀ j₀ ⟨1, hM⟩),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩
  rw [cscmaSystemDiversityOrder_def]
  simp only [hneSet, ↓reduceDIte]
  exact Finset.le_inf' hneSet _ fun q hq ↦ hge q.1 q.2 (Finset.mem_offDiag.mp hq).2.2

private lemma sum_pow_three_int_ne_zero :
    ∀ {L : ℕ} (c : Fin L → ℤ),
      (∀ j, c j = -1 ∨ c j = 0 ∨ c j = 1) → (∃ j, c j ≠ 0) →
        ∑ j : Fin L, c j * (3 : ℤ) ^ j.val ≠ 0
  | 0, _, _, ⟨j, _⟩ => Fin.elim0 j
  | L + 1, c, hc, ⟨j₀, hj₀⟩ => by
      rw [Fin.sum_univ_succ]
      have hfactor : ∑ i : Fin L, c i.succ * (3 : ℤ) ^ (i.val + 1) =
          3 * ∑ i : Fin L, c i.succ * (3 : ℤ) ^ i.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ]; ring
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, hfactor]
      by_cases h0 : c 0 = 0
      · have hex : ∃ i : Fin L, c i.succ ≠ 0 :=
          Fin.cases (fun h ↦ absurd h0 h) (fun i hi ↦ ⟨i, hi⟩) j₀ hj₀
        have hih := sum_pow_three_int_ne_zero (fun i : Fin L ↦ c i.succ) (fun i ↦ hc i.succ) hex
        omega
      · rcases hc 0 with h | h | h <;> omega

private lemma sum_pow_three_ne_zero {L : ℕ} (c : Fin L → ℤ)
    (hc : ∀ j, c j = -1 ∨ c j = 0 ∨ c j = 1) (hex : ∃ j, c j ≠ 0) :
    ∑ j : Fin L, (c j : ℝ) * (3 : ℝ) ^ j.val ≠ 0 := by
  have hcast : ((∑ j : Fin L, c j * (3 : ℤ) ^ j.val : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (sum_pow_three_int_ne_zero c hc hex)
  simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow] using hcast

/-- Overloaded `(N + 1) × (N + 2)` SCMA witness codebook (`N < K < J`, overloading `> 100%`)
achieving full SSD-SCMA diversity order `2 * N` and full C-SCMA diversity order `N` for every
`N ≥ 1`. -/
def fullDiversityWitness (N : ℕ) : ScmaCodebookSystem (N + 1) (N + 2) N 2 where
  graph := ⟨fun _ ↦ ⟨fun n ↦ ⟨n.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩⟩
  userCode j m _ := if m = 0 then 0 else ⟨(3 : ℝ) ^ j.val, (3 : ℝ) ^ j.val⟩

/-- Definitional unfolding of the factor graph of `fullDiversityWitness`. -/
theorem fullDiversityWitness_graph_def (N : ℕ) :
    (fullDiversityWitness N).graph =
      ⟨fun _ ↦ ⟨fun n ↦ ⟨n.val, by omega⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩⟩ := by rfl

/-- Definitional unfolding of `userCode` for `fullDiversityWitness`. -/
theorem fullDiversityWitness_userCode_def (N : ℕ) (j : Fin (N + 2)) (m : Fin 2) (n : Fin N) :
    (fullDiversityWitness N).userCode j m n =
      if m = 0 then 0 else ⟨(3 : ℝ) ^ j.val, (3 : ℝ) ^ j.val⟩ := by rfl

private lemma fullDiversityWitness_iq_diff_ne_zero (N : ℕ)
    {m mHat : Fin (N + 2) → Fin 2} (hne : m ≠ mHat) (n : Fin N) (l : Bool) :
    (fullDiversityWitness N).iqVec m (⟨n.val, by omega⟩, l) -
      (fullDiversityWitness N).iqVec mHat (⟨n.val, by omega⟩, l) ≠ 0 := by
  let k : Fin (N + 1) := ⟨n.val, by omega⟩
  let c : Fin (N + 2) → ℤ := fun j ↦ (if m j = 0 then 0 else 1) - (if mHat j = 0 then 0 else 1)
  have hc : ∀ j, c j = -1 ∨ c j = 0 ∨ c j = 1 := fun j ↦ by dsimp only [c]; split_ifs <;> omega
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hex : ∃ j, c j ≠ 0 := by
    rcases Function.ne_iff.mp hne with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    dsimp only [c]
    rcases hfin2 (m j) with h1 | h1 <;> rcases hfin2 (mHat j) with h2 | h2 <;> simp_all
  have hcoord : ∀ (u : Fin (N + 2) → Fin 2) (j : Fin (N + 2)),
      (if l then ((fullDiversityWitness N).sparseCodeword j (u j) k).im
        else ((fullDiversityWitness N).sparseCodeword j (u j) k).re) =
        ((if u j = 0 then (0 : ℤ) else 1 : ℤ) : ℝ) * (3 : ℝ) ^ j.val := fun u j ↦ by
    have hk : k = (fullDiversityWitness N).graph.supp j n := rfl
    rw [hk, ScmaCodebookSystem.sparseCodeword_supp, fullDiversityWitness_userCode_def]
    by_cases hu : u j = 0 <;> cases l <;> simp [hu]
  have hsum :
      (fullDiversityWitness N).iqVec m (k, l) - (fullDiversityWitness N).iqVec mHat (k, l) =
        ∑ j : Fin (N + 2), (c j : ℝ) * (3 : ℝ) ^ j.val := by
    rw [ScmaCodebookSystem.iqVec_apply, ScmaCodebookSystem.iqVec_apply,
      ScmaCodebookSystem.superimposedComplex_apply, ScmaCodebookSystem.superimposedComplex_apply]
    cases l
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := hcoord m j; have h2 := hcoord mHat j
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      rw [h1, h2]; dsimp only [c]; push_cast; ring
    · simp only [↓reduceIte, Complex.im_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := hcoord m j; have h2 := hcoord mHat j
      simp only [↓reduceIte] at h1 h2
      rw [h1, h2]; dsimp only [c]; push_cast; ring
  rw [hsum]
  exact sum_pow_three_ne_zero c hc hex

/-- Lemma 3 (SSD-SCMA attainment): `fullDiversityWitness N` attains DO `2 * N`. -/
theorem fullDiversityWitness_systemDiversityOrder (N : ℕ) :
    (fullDiversityWitness N).systemDiversityOrder = 2 * N := by
  refine (fullDiversityWitness N).systemDiversityOrder_eq_two_mul_N_of_ge (by omega) (by omega) ?_
  intro m mHat hne
  let f : Fin N × Bool ↪ Fin (N + 1) × Bool :=
    ⟨fun p ↦ (⟨p.1.val, by omega⟩, p.2), fun _ _ h ↦
      Prod.ext (Fin.ext (congrArg (fun x : Fin (N + 1) × Bool ↦ x.1.val) h))
        (congrArg (fun x : Fin (N + 1) × Bool ↦ x.2) h)⟩
  have hsub : Finset.univ.map f ⊆ (fullDiversityWitness N).pairActiveCoords m mHat := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨⟨n, l⟩, _, rfl⟩
    rw [ScmaCodebookSystem.mem_pairActiveCoords, ScmaCodebookSystem.pairElemDist_def]
    exact pow_ne_zero 2 (fullDiversityWitness_iq_diff_ne_zero N hne n l)
  calc 2 * N
      = (Finset.univ.map f).card := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, mul_comm]
    _ ≤ ((fullDiversityWitness N).pairActiveCoords m mHat).card := Finset.card_le_card hsub
    _ = (fullDiversityWitness N).pairDiversityOrder m mHat :=
        ((fullDiversityWitness N).pairDiversityOrder_def m mHat).symm

/-- Lemma 3 (C-SCMA attainment): `fullDiversityWitness N` attains C-SCMA DO `N`. -/
theorem fullDiversityWitness_cscmaSystemDiversityOrder (N : ℕ) :
    (fullDiversityWitness N).cscmaSystemDiversityOrder = N := by
  refine (fullDiversityWitness N).cscmaSystemDiversityOrder_eq_N_of_ge (by omega) (by omega) ?_
  intro m mHat hne
  let f : Fin N ↪ Fin (N + 1) :=
    ⟨fun n ↦ ⟨n.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsub : Finset.univ.map f ⊆ (fullDiversityWitness N).cscmaPairActiveCoords m mHat := by
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨n, _, rfl⟩
    rw [ScmaCodebookSystem.mem_cscmaPairActiveCoords]
    intro heq
    have hre := fullDiversityWitness_iq_diff_ne_zero N hne n false
    have heq' : (fullDiversityWitness N).superimposedComplex m ⟨n.val, by omega⟩ =
        (fullDiversityWitness N).superimposedComplex mHat ⟨n.val, by omega⟩ := heq
    rw [ScmaCodebookSystem.iqVec_apply, ScmaCodebookSystem.iqVec_apply] at hre
    simp only [Bool.false_eq_true, ↓reduceIte, heq', sub_self] at hre
    exact hre rfl
  calc N
      = (Finset.univ.map f).card := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((fullDiversityWitness N).cscmaPairActiveCoords m mHat).card := Finset.card_le_card hsub
    _ = (fullDiversityWitness N).cscmaPairDiversityOrder m mHat :=
        ((fullDiversityWitness N).cscmaPairDiversityOrder_def m mHat).symm

/-- `fullDiversityWitness N` has an injective I/Q signal constellation for every `N ≥ 1`. -/
theorem fullDiversityWitness_iqVec_injective {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (fullDiversityWitness N).iqVec := by
  intro m mHat h
  by_contra hne
  exact fullDiversityWitness_iq_diff_ne_zero N hne ⟨0, hN⟩ false (sub_eq_zero.mpr (congr_fun h _))

end Lemma3

/-! ### 3. Section IV-B: P-CB Design Metrics (Eqs. (23)–(29)) -/

section PcbDesignMetrics

variable {K J N M b : ℕ}

/-- Pairwise single-user diversity order (`Section IV-B`, Eq. (23), `main.tex:838`). -/
def ScmaCodebookSystem.userPairDiversityOrder (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m₁ m₂ : Fin M) : ℕ :=
  (Finset.univ.filter fun n : Fin N ↦ (S.userCode j m₁ n).re ≠ (S.userCode j m₂ n).re).card +
  (Finset.univ.filter fun n : Fin N ↦ (S.userCode j m₁ n).im ≠ (S.userCode j m₂ n).im).card

/-- Definitional unfolding of `ScmaCodebookSystem.userPairDiversityOrder`. -/
theorem ScmaCodebookSystem.userPairDiversityOrder_def (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m₁ m₂ : Fin M) :
    S.userPairDiversityOrder j m₁ m₂ =
      (Finset.univ.filter fun n : Fin N ↦ (S.userCode j m₁ n).re ≠ (S.userCode j m₂ n).re).card +
      (Finset.univ.filter fun n : Fin N ↦ (S.userCode j m₁ n).im ≠ (S.userCode j m₂ n).im).card :=
  by rfl

/-- Single-user diversity order `DO(X_j)` of user `j` (minimum over distinct codeword pairs,
`0` if `M < 2`). -/
def ScmaCodebookSystem.userDiversityOrder (S : ScmaCodebookSystem K J N M) (j : Fin J) : ℕ :=
  if h : (Finset.univ : Finset (Fin M)).offDiag.Nonempty then
    (Finset.univ : Finset (Fin M)).offDiag.inf' h fun q ↦ S.userPairDiversityOrder j q.1 q.2
  else 0

/-- Definitional unfolding of `ScmaCodebookSystem.userDiversityOrder`. -/
theorem ScmaCodebookSystem.userDiversityOrder_def (S : ScmaCodebookSystem K J N M) (j : Fin J) :
    S.userDiversityOrder j =
      if h : (Finset.univ : Finset (Fin M)).offDiag.Nonempty then
        (Finset.univ : Finset (Fin M)).offDiag.inf' h fun q ↦ S.userPairDiversityOrder j q.1 q.2
      else 0 := by rfl

private def suppBoolEmb (S : ScmaCodebookSystem K J N M) (j : Fin J) (l : Bool) :
    Fin N ↪ Fin K × Bool where
  toFun n := (S.graph.supp j n, l)
  inj' _ _ h := (S.graph.supp j).inj' (congrArg Prod.fst h)

private lemma pairActiveCoords_update_eq_map (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin J → Fin M) {m₁ : Fin M} (hm₁ : m j = m₁) (m₂ : Fin M) :
    S.pairActiveCoords m (Function.update m j m₂) =
      ((Finset.univ.filter fun n : Fin N ↦
          (S.userCode j m₁ n).re ≠ (S.userCode j m₂ n).re).map (suppBoolEmb S j false)) ∪
      ((Finset.univ.filter fun n : Fin N ↦
          (S.userCode j m₁ n).im ≠ (S.userCode j m₂ n).im).map (suppBoolEmb S j true)) := by
  ext ⟨k, l⟩
  simp only [ScmaCodebookSystem.mem_pairActiveCoords, ScmaCodebookSystem.pairElemDist_def,
    Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdiff : S.superimposedComplex m k - S.superimposedComplex (Function.update m j m₂) k =
      S.sparseCodeword j m₁ k - S.sparseCodeword j m₂ k := by
    rw [S.superimposedComplex_sub_update j m m₂ k, hm₁]
  cases l
  · have hre : S.iqVec m (k, false) - S.iqVec (Function.update m j m₂) (k, false) =
        (S.sparseCodeword j m₁ k).re - (S.sparseCodeword j m₂ k).re := by
      have := congrArg Complex.re hdiff
      simpa [ScmaCodebookSystem.iqVec_apply] using this
    rw [hre, ne_eq, sq_eq_zero_iff, sub_eq_zero]
    constructor
    · intro hne
      have hk : k ∈ S.graph.userResources j := by
        by_contra hnot
        rw [S.sparseCodeword_eq_zero_of_notMem m₁ hnot,
          S.sparseCodeword_eq_zero_of_notMem m₂ hnot] at hne
        exact hne rfl
      rcases S.graph.mem_userResources.mp hk with ⟨n, rfl⟩
      left; refine ⟨n, ?_, rfl⟩
      simpa using hne
    · rintro (⟨n, hne, h⟩ | ⟨_, _, h⟩)
      · have hk : S.graph.supp j n = k := congrArg Prod.fst h
        rw [← hk]; simpa using hne
      · exact absurd (congrArg Prod.snd h).symm Bool.false_ne_true
  · have him : S.iqVec m (k, true) - S.iqVec (Function.update m j m₂) (k, true) =
        (S.sparseCodeword j m₁ k).im - (S.sparseCodeword j m₂ k).im := by
      have := congrArg Complex.im hdiff
      simpa [ScmaCodebookSystem.iqVec_apply] using this
    rw [him, ne_eq, sq_eq_zero_iff, sub_eq_zero]
    constructor
    · intro hne
      have hk : k ∈ S.graph.userResources j := by
        by_contra hnot
        rw [S.sparseCodeword_eq_zero_of_notMem m₁ hnot,
          S.sparseCodeword_eq_zero_of_notMem m₂ hnot] at hne
        exact hne rfl
      rcases S.graph.mem_userResources.mp hk with ⟨n, rfl⟩
      right; refine ⟨n, ?_, rfl⟩
      simpa using hne
    · rintro (⟨_, _, h⟩ | ⟨n, hne, h⟩)
      · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
      · have hk : S.graph.supp j n = k := congrArg Prod.fst h
        rw [← hk]; simpa using hne

/-- Single-user pairwise diversity order equals the multiuser pairwise diversity order of the
corresponding single-user update error event. -/
theorem ScmaCodebookSystem.userPairDiversityOrder_eq_pairDiversityOrder_update
    (S : ScmaCodebookSystem K J N M) (j : Fin J) (m : Fin J → Fin M) {m₁ : Fin M}
    (hm₁ : m j = m₁) (m₂ : Fin M) :
    S.userPairDiversityOrder j m₁ m₂ = S.pairDiversityOrder m (Function.update m j m₂) := by
  rw [pairDiversityOrder_def, pairActiveCoords_update_eq_map S j m hm₁ m₂,
    Finset.card_union_of_disjoint]
  · simp [userPairDiversityOrder_def]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨_, _, h⟩
    exact Bool.false_ne_true (congrArg Prod.snd h).symm

/-- Single-user diversity order is always bounded above by `2 * N`. -/
theorem ScmaCodebookSystem.userDiversityOrder_le_two_mul_N (S : ScmaCodebookSystem K J N M)
    (j : Fin J) : S.userDiversityOrder j ≤ 2 * N := by
  rw [userDiversityOrder_def]
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    refine (Finset.inf'_le (fun p : Fin M × Fin M ↦ S.userPairDiversityOrder j p.1 p.2) hq).trans ?_
    rw [userPairDiversityOrder_def]
    have h1 : (Finset.univ.filter fun n : Fin N ↦
        (S.userCode j q.1 n).re ≠ (S.userCode j q.2 n).re).card ≤ N :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    have h2 : (Finset.univ.filter fun n : Fin N ↦
        (S.userCode j q.1 n).im ≠ (S.userCode j q.2 n).im).card ≤ N :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  · exact Nat.zero_le _

/-- Appendix A `AMI-CB1` achieves full single-user diversity order `2 * N = 4` for every user. -/
theorem amiCB1Codebook_userDiversityOrder (j : Fin 6) :
    amiCB1Codebook.userDiversityOrder j = 4 := by
  refine le_antisymm (amiCB1Codebook.userDiversityOrder_le_two_mul_N j) ?_
  have hne : (Finset.univ : Finset (Fin 4)).offDiag.Nonempty :=
    ⟨(0, 1), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by decide⟩⟩
  rw [ScmaCodebookSystem.userDiversityOrder_def]
  simp only [hne, ↓reduceDIte]
  refine Finset.le_inf' hne _ fun q hq ↦ ?_
  have hqne : q.1 ≠ q.2 := (Finset.mem_offDiag.mp hq).2.2
  rw [ScmaCodebookSystem.userPairDiversityOrder_def]
  have hre : Finset.univ.filter (fun n : Fin 2 ↦
      (amiCB1Codebook.userCode j q.1 n).re ≠ (amiCB1Codebook.userCode j q.2 n).re) =
      Finset.univ := Finset.filter_true_of_mem fun n _ ↦
    (amiCB1Codebook_singleUser_iqDistinct j hqne n).1
  have him : Finset.univ.filter (fun n : Fin 2 ↦
      (amiCB1Codebook.userCode j q.1 n).im ≠ (amiCB1Codebook.userCode j q.2 n).im) =
      Finset.univ := Finset.filter_true_of_mem fun n _ ↦
    (amiCB1Codebook_singleUser_iqDistinct j hqne n).2
  rw [hre, him]; simp

/-- Single-user I/Q product distance `d_{P, i, l}^{X_j}` (`Section IV-B`, Eq. (24)). -/
def ScmaCodebookSystem.userPairProdDist (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m₁ m₂ : Fin M) : ℝ :=
  (∏ n ∈ Finset.univ.filter (fun n : Fin N ↦ (S.userCode j m₁ n).re ≠ (S.userCode j m₂ n).re),
      ((S.userCode j m₁ n).re - (S.userCode j m₂ n).re) ^ 2) *
  (∏ n ∈ Finset.univ.filter (fun n : Fin N ↦ (S.userCode j m₁ n).im ≠ (S.userCode j m₂ n).im),
      ((S.userCode j m₁ n).im - (S.userCode j m₂ n).im) ^ 2)

/-- Definitional unfolding of `ScmaCodebookSystem.userPairProdDist`. -/
theorem ScmaCodebookSystem.userPairProdDist_def (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m₁ m₂ : Fin M) :
    S.userPairProdDist j m₁ m₂ =
      (∏ n ∈ Finset.univ.filter (fun n : Fin N ↦ (S.userCode j m₁ n).re ≠ (S.userCode j m₂ n).re),
          ((S.userCode j m₁ n).re - (S.userCode j m₂ n).re) ^ 2) *
      (∏ n ∈ Finset.univ.filter (fun n : Fin N ↦ (S.userCode j m₁ n).im ≠ (S.userCode j m₂ n).im),
          ((S.userCode j m₁ n).im - (S.userCode j m₂ n).im) ^ 2) := by rfl

/-- Single-user I/Q product distance is strictly positive. -/
theorem ScmaCodebookSystem.userPairProdDist_pos (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m₁ m₂ : Fin M) : 0 < S.userPairProdDist j m₁ m₂ := by
  rw [userPairProdDist_def]
  exact mul_pos
    (Finset.prod_pos fun _ hn ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr (Finset.mem_filter.mp hn).2))
    (Finset.prod_pos fun _ hn ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr (Finset.mem_filter.mp hn).2))

/-- Modified minimum product distance `d_{MMPD}^{X_j}` of user `j` (`Section IV-B`, Eq. (24)). -/
def ScmaCodebookSystem.userMmpd (S : ScmaCodebookSystem K J N M) (j : Fin J) : ℝ :=
  if h : (Finset.univ : Finset (Fin M)).offDiag.Nonempty then
    (Finset.univ : Finset (Fin M)).offDiag.inf' h fun q ↦ S.userPairProdDist j q.1 q.2
  else 0

/-- Definitional unfolding of `ScmaCodebookSystem.userMmpd`. -/
theorem ScmaCodebookSystem.userMmpd_def (S : ScmaCodebookSystem K J N M) (j : Fin J) :
    S.userMmpd j =
      if h : (Finset.univ : Finset (Fin M)).offDiag.Nonempty then
        (Finset.univ : Finset (Fin M)).offDiag.inf' h fun q ↦ S.userPairProdDist j q.1 q.2
      else 0 := by rfl

/-- `userMmpd` is bounded above by every off-diagonal single-user product distance. -/
theorem ScmaCodebookSystem.userMmpd_le (S : ScmaCodebookSystem K J N M) (j : Fin J)
    {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) : S.userMmpd j ≤ S.userPairProdDist j m₁ m₂ := by
  have hmem : (m₁, m₂) ∈ (Finset.univ : Finset (Fin M)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
  have hneSet : (Finset.univ : Finset (Fin M)).offDiag.Nonempty := ⟨(m₁, m₂), hmem⟩
  rw [userMmpd_def]; simp only [hneSet, ↓reduceDIte]
  exact Finset.inf'_le (fun q : Fin M × Fin M ↦ S.userPairProdDist j q.1 q.2) hmem

/-- `userMmpd` is nonnegative. -/
theorem ScmaCodebookSystem.userMmpd_nonneg (S : ScmaCodebookSystem K J N M) (j : Fin J) :
    0 ≤ S.userMmpd j := by
  rw [userMmpd_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun q _ ↦ (S.userPairProdDist_pos j q.1 q.2).le
  · exact le_rfl

/-- System modified minimum product distance `d_{MMPD}^{X} = min_j d_{MMPD}^{X_j}` (Eq. (25)). -/
def ScmaCodebookSystem.systemMmpd (S : ScmaCodebookSystem K J N M) : ℝ :=
  if h : (Finset.univ : Finset (Fin J)).Nonempty then
    Finset.univ.inf' h fun j ↦ S.userMmpd j
  else 0

/-- Definitional unfolding of `ScmaCodebookSystem.systemMmpd`. -/
theorem ScmaCodebookSystem.systemMmpd_def (S : ScmaCodebookSystem K J N M) :
    S.systemMmpd =
      if h : (Finset.univ : Finset (Fin J)).Nonempty then
        Finset.univ.inf' h fun j ↦ S.userMmpd j
      else 0 := by rfl

/-- `systemMmpd` is bounded above by every user's `userMmpd`. -/
theorem ScmaCodebookSystem.systemMmpd_le (S : ScmaCodebookSystem K J N M) (j : Fin J) :
    S.systemMmpd ≤ S.userMmpd j := by
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [systemMmpd_def]; simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun i : Fin J ↦ S.userMmpd i) (Finset.mem_univ j)

/-- For a single-user error event `m → Function.update m j m₂` (`m j = m₁`), the reciprocal
product of active element-wise distances equals `(userPairProdDist j m₁ m₂)⁻¹`
(`Section IV-B`, `main.tex:843`). -/
theorem ScmaCodebookSystem.prod_inv_pairElemDist_update_eq_inv_userPairProdDist
    (S : ScmaCodebookSystem K J N M) (j : Fin J) (m : Fin J → Fin M) {m₁ : Fin M}
    (hm₁ : m j = m₁) (m₂ : Fin M) :
    ∏ p ∈ S.pairActiveCoords m (Function.update m j m₂),
        (S.pairElemDist m (Function.update m j m₂) p)⁻¹ =
      (S.userPairProdDist j m₁ m₂)⁻¹ := by
  rw [pairActiveCoords_update_eq_map S j m hm₁ m₂, Finset.prod_union, Finset.prod_map,
    Finset.prod_map, userPairProdDist_def, mul_inv]
  · congr 1
    · rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ congrArg Inv.inv ?_
      have hdiff := congrArg Complex.re
        (S.superimposedComplex_sub_update j m m₂ (S.graph.supp j n))
      rw [hm₁, S.sparseCodeword_supp, S.sparseCodeword_supp] at hdiff
      rw [pairElemDist_def]
      change (S.iqVec m (S.graph.supp j n, false) -
        S.iqVec (Function.update m j m₂) (S.graph.supp j n, false)) ^ 2 = _
      rw [iqVec_apply, iqVec_apply]
      simpa using congrArg (· ^ 2) hdiff
    · rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ congrArg Inv.inv ?_
      have hdiff := congrArg Complex.im
        (S.superimposedComplex_sub_update j m m₂ (S.graph.supp j n))
      rw [hm₁, S.sparseCodeword_supp, S.sparseCodeword_supp] at hdiff
      rw [pairElemDist_def]
      change (S.iqVec m (S.graph.supp j n, true) -
        S.iqVec (Function.update m j m₂) (S.graph.supp j n, true)) ^ 2 = _
      rw [iqVec_apply, iqVec_apply]
      simpa using congrArg (· ^ 2) hdiff
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨_, _, h⟩
    exact Bool.false_ne_true (congrArg Prod.snd h).symm

/-- Pairwise coding gain of a single-user error event in terms of `userPairDiversityOrder` and
`userPairProdDist`. -/
theorem ScmaCodebookSystem.pairCodingGain_update_eq (S : ScmaCodebookSystem K J N M)
    (j : Fin J) (m : Fin J → Fin M) {m₁ : Fin M} (hm₁ : m j = m₁) (m₂ : Fin M) :
    S.pairCodingGain m (Function.update m j m₂) =
      (Nat.choose (2 * S.userPairDiversityOrder j m₁ m₂ - 1)
        (S.userPairDiversityOrder j m₁ m₂) : ℝ) * (S.userPairProdDist j m₁ m₂)⁻¹ := by
  rw [pairCodingGain_def, S.userPairDiversityOrder_eq_pairDiversityOrder_update j m hm₁ m₂,
    S.prod_inv_pairElemDist_update_eq_inv_userPairProdDist j m hm₁ m₂]

/-- Minimum active element-wise squared distance `τ_min^X` (`Section IV-B`, Eq. (26),
`main.tex:864`), or `0` if empty. -/
def ScmaCodebookSystem.minPairElemDist (S : ScmaCodebookSystem K J N M) : ℝ :=
  let activePairs := (Finset.univ : Finset (Fin J → Fin M)).offDiag.sigma
    fun q ↦ S.pairActiveCoords q.1 q.2
  if h : activePairs.Nonempty then activePairs.inf' h fun x ↦ S.pairElemDist x.1.1 x.1.2 x.2
  else 0

/-- Definitional unfolding of `ScmaCodebookSystem.minPairElemDist`. -/
theorem ScmaCodebookSystem.minPairElemDist_def (S : ScmaCodebookSystem K J N M) :
    S.minPairElemDist =
      let activePairs := (Finset.univ : Finset (Fin J → Fin M)).offDiag.sigma
        fun q ↦ S.pairActiveCoords q.1 q.2
      if h : activePairs.Nonempty then activePairs.inf' h fun x ↦ S.pairElemDist x.1.1 x.1.2 x.2
      else 0 := by rfl

/-- `minPairElemDist` is nonnegative. -/
theorem ScmaCodebookSystem.minPairElemDist_nonneg (S : ScmaCodebookSystem K J N M) :
    0 ≤ S.minPairElemDist := by
  rw [minPairElemDist_def]; dsimp only
  split_ifs with h
  · exact Finset.le_inf' h _ fun x _ ↦ S.pairElemDist_nonneg x.1.1 x.1.2 x.2
  · exact le_rfl

/-- `minPairElemDist` is bounded above by every active element-wise squared distance between
distinct multiuser messages. -/
theorem ScmaCodebookSystem.minPairElemDist_le (S : ScmaCodebookSystem K J N M)
    {m mHat : Fin J → Fin M} (hne : m ≠ mHat) {p : Fin K × Bool}
    (hp : p ∈ S.pairActiveCoords m mHat) :
    S.minPairElemDist ≤ S.pairElemDist m mHat p := by
  let activePairs := (Finset.univ : Finset (Fin J → Fin M)).offDiag.sigma
    fun q ↦ S.pairActiveCoords q.1 q.2
  have hmem : (⟨(m, mHat), p⟩ : Sigma fun _ : (Fin J → Fin M) × (Fin J → Fin M) ↦
      Fin K × Bool) ∈ activePairs :=
    Finset.mem_sigma.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, hp⟩
  have hneSet : activePairs.Nonempty := ⟨_, hmem⟩
  rw [minPairElemDist_def]; dsimp only
  split_ifs with h
  · exact Finset.inf'_le (fun x ↦ S.pairElemDist x.1.1 x.1.2 x.2) hmem
  · exact absurd hneSet h

/-- Pairwise complex product distance of a mother constellation `C` (`Section IV-B`, Eq. (28)). -/
def mcPairProdDist (C : Fin N → Fin M → ℂ) (m₁ m₂ : Fin M) : ℝ :=
  ∏ n ∈ Finset.univ.filter (fun n : Fin N ↦ C n m₁ ≠ C n m₂), ‖C n m₁ - C n m₂‖ ^ 2

/-- Definitional unfolding of `mcPairProdDist`. -/
theorem mcPairProdDist_def (C : Fin N → Fin M → ℂ) (m₁ m₂ : Fin M) :
    mcPairProdDist C m₁ m₂ =
      ∏ n ∈ Finset.univ.filter (fun n : Fin N ↦ C n m₁ ≠ C n m₂), ‖C n m₁ - C n m₂‖ ^ 2 := by rfl

/-- Mother constellation minimum product distance `d_{MPD}^{C_{MC}}` (`Section IV-B`, Eq. (28)),
or `0` when `M < 2`. -/
def mcMpd (C : Fin N → Fin M → ℂ) : ℝ :=
  if h : (Finset.univ : Finset (Fin M)).offDiag.Nonempty then
    (Finset.univ : Finset (Fin M)).offDiag.inf' h fun q ↦ mcPairProdDist C q.1 q.2
  else 0

/-- Definitional unfolding of `mcMpd`. -/
theorem mcMpd_def (C : Fin N → Fin M → ℂ) :
    mcMpd C =
      if h : (Finset.univ : Finset (Fin M)).offDiag.Nonempty then
        (Finset.univ : Finset (Fin M)).offDiag.inf' h fun q ↦ mcPairProdDist C q.1 q.2
      else 0 := by rfl

/-- Mother constellation MPD is nonnegative. -/
theorem mcMpd_nonneg (C : Fin N → Fin M → ℂ) : 0 ≤ mcMpd C := by
  rw [mcMpd_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun q _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  · exact le_rfl

/-- `mcMpd` is bounded above by every off-diagonal pairwise complex product distance. -/
theorem mcMpd_le (C : Fin N → Fin M → ℂ) {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) :
    mcMpd C ≤ mcPairProdDist C m₁ m₂ := by
  have hmem : (m₁, m₂) ∈ (Finset.univ : Finset (Fin M)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
  have hneSet : (Finset.univ : Finset (Fin M)).offDiag.Nonempty := ⟨(m₁, m₂), hmem⟩
  rw [mcMpd_def]; simp only [hneSet, ↓reduceDIte]
  exact Finset.inf'_le (fun q : Fin M × Fin M ↦ mcPairProdDist C q.1 q.2) hmem

/-- Diagonal unitary phase rotation `phaseRotMatrix θ` preserves `mcMpd`. -/
theorem mcMpd_phaseRotMatrix (θ : Fin N → ℝ) (C : Fin N → Fin M → ℂ) :
    mcMpd (fun n m ↦ (phaseRotMatrix θ * Matrix.of C) n m) = mcMpd C := by
  have hentry : ∀ n m, (phaseRotMatrix θ * Matrix.of C) n m =
      Complex.exp ((θ n : ℂ) * Complex.I) * C n m := fun n m ↦ by
    rw [phaseRotMatrix_def, Matrix.diagonal_mul]; rfl
  have hpair : ∀ m₁ m₂ : Fin M,
      mcPairProdDist (fun n m ↦ (phaseRotMatrix θ * Matrix.of C) n m) m₁ m₂ =
        mcPairProdDist C m₁ m₂ := fun m₁ m₂ ↦ by
    rw [mcPairProdDist_def, mcPairProdDist_def]
    have hfilt : Finset.univ.filter (fun n : Fin N ↦
        (phaseRotMatrix θ * Matrix.of C) n m₁ ≠ (phaseRotMatrix θ * Matrix.of C) n m₂) =
        Finset.univ.filter (fun n : Fin N ↦ C n m₁ ≠ C n m₂) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hentry, ne_eq,
        mul_eq_mul_left_iff, Complex.exp_ne_zero, or_false]
    rw [hfilt]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [hentry, hentry, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [mcMpd_def, hpair]

/-- P-CB Rayleigh-fading bit-labeling cost `Π_R(ξ_j)` (`Section IV-B`, Eq. (29),
`main.tex:907`). -/
def labelingCostPep (B : BitCodebookSystem K J N M b) (j : Fin J) : ℝ :=
  ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.filter (fun m₂ : Fin M ↦ m₁.val < m₂.val),
    (B.userBitHammingDist j m₁ m₂ : ℝ) / B.toScmaCodebookSystem.userPairProdDist j m₁ m₂

/-- Definitional unfolding of `labelingCostPep`. -/
theorem labelingCostPep_def (B : BitCodebookSystem K J N M b) (j : Fin J) :
    labelingCostPep B j =
      ∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.filter (fun m₂ : Fin M ↦ m₁.val < m₂.val),
        (B.userBitHammingDist j m₁ m₂ : ℝ) / B.toScmaCodebookSystem.userPairProdDist j m₁ m₂ := by
  rfl

/-- P-CB Rayleigh-fading bit-labeling cost is nonnegative. -/
theorem labelingCostPep_nonneg (B : BitCodebookSystem K J N M b) (j : Fin J) :
    0 ≤ labelingCostPep B j := by
  rw [labelingCostPep_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Nat.cast_nonneg _) (B.toScmaCodebookSystem.userPairProdDist_pos j _ _).le

/-- Upper bound on `labelingCostPep` in terms of `userMmpd` whenever `0 < userMmpd`. -/
theorem labelingCostPep_le_div_userMmpd (B : BitCodebookSystem K J N M b) (j : Fin J)
    (hmmpd : 0 < B.toScmaCodebookSystem.userMmpd j) :
    labelingCostPep B j ≤
      (∑ m₁ : Fin M, ∑ m₂ ∈ Finset.univ.filter (fun m₂ : Fin M ↦ m₁.val < m₂.val),
        (B.userBitHammingDist j m₁ m₂ : ℝ)) / B.toScmaCodebookSystem.userMmpd j := by
  rw [labelingCostPep_def, Finset.sum_div]
  refine Finset.sum_le_sum fun m₁ _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun m₂ hm₂ ↦ ?_
  have hne : m₁ ≠ m₂ := fun h ↦ Nat.ne_of_lt (Finset.mem_filter.mp hm₂).2 (congrArg Fin.val h)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmmpd
    (B.toScmaCodebookSystem.userMmpd_le j hne)

end PcbDesignMetrics

/-! ### 4. Section IV-C: Asymptotic Relationship Between P-CB and AMI-CB & Remark 4 -/

section AsymptoticEquivalence

variable {K J N M : ℕ}

private lemma sum_offDiag_eq_sum_erase {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α → ℝ) :
    ∑ m : α, ∑ p ∈ Finset.univ.erase m, f m p =
      ∑ q ∈ (Finset.univ : Finset α).offDiag, f q.1 q.2 := by
  have hoff : (Finset.univ : Finset α).offDiag =
      (Finset.univ ×ˢ Finset.univ).filter fun q : α × α ↦ q.1 ≠ q.2 := by
    ext ⟨a, b⟩; simp [Finset.mem_offDiag]
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext p; simp [ne_comm]) fun _ _ ↦ rfl

private lemma eventually_lt_of_tendsto_lt {α : Type*} {l : Filter α} {f g : α → ℝ}
    {a b : ℝ} (hab : a < b) (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    ∀ᶠ x in l, f x < g x := by
  filter_upwards [hf.eventually (Iio_mem_nhds (show a < (a + b) / 2 by linarith)),
    hg.eventually (Ioi_mem_nhds (show (a + b) / 2 < b by linarith))] with x hx1 hx2
  linarith

private lemma tendsto_sum_offDiag_div_pow {α : Type*} [Fintype α]
    (F : ℝ → α → α → ℝ) (d : α → α → ℕ) (L : α → α → ℝ) (G : ℕ)
    (hle : ∀ q ∈ (Finset.univ : Finset α).offDiag, G ≤ d q.1 q.2)
    (hlim : ∀ q ∈ (Finset.univ : Finset α).offDiag,
      Tendsto (fun N0 : ℝ ↦ F N0 q.1 q.2 / (4 * N0) ^ d q.1 q.2) (𝓝[>] 0) (𝓝 (L q.1 q.2))) :
    Tendsto (fun N0 : ℝ ↦ (∑ q ∈ (Finset.univ : Finset α).offDiag, F N0 q.1 q.2) / (4 * N0) ^ G)
      (𝓝[>] 0)
      (𝓝 (∑ q ∈ (Finset.univ : Finset α).offDiag.filter (fun q ↦ d q.1 q.2 = G), L q.1 q.2)) := by
  set off := (Finset.univ : Finset α).offDiag
  have hterm : ∀ q ∈ off,
      Tendsto (fun N0 : ℝ ↦ F N0 q.1 q.2 / (4 * N0) ^ G) (𝓝[>] 0)
        (𝓝 (if d q.1 q.2 = G then L q.1 q.2 else 0)) := fun q hq ↦ by
    have hqle := hle q hq
    by_cases heq : d q.1 q.2 = G
    · simp only [heq, ↓reduceIte]; exact heq ▸ hlim q hq
    · simp only [heq, ↓reduceIte]
      have hpow : Tendsto (fun N0 : ℝ ↦ (4 * N0) ^ (d q.1 q.2 - G)) (𝓝[>] 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun N0 : ℝ ↦ (4 * N0) ^ (d q.1 q.2 - G)) 0 :=
          (continuousAt_const.mul continuousAt_id).pow _
        have hzero : (4 * (0 : ℝ)) ^ (d q.1 q.2 - G) = 0 := by rw [mul_zero, zero_pow (by omega)]
        simpa only [hzero] using
          tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hcont.tendsto
      have hmul := (hlim q hq).mul hpow
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
      have h4 : (4 * N0) ≠ 0 := by positivity
      have hsplit : (4 * N0) ^ d q.1 q.2 = (4 * N0) ^ G * (4 * N0) ^ (d q.1 q.2 - G) := by
        rw [← pow_add, Nat.add_sub_of_le hqle]
      rw [hsplit]; field_simp [h4]
  have hsum := tendsto_finsetSum off hterm
  rw [← Finset.sum_filter] at hsum
  exact hsum.congr fun N0 ↦ (Finset.sum_div _ _ _).symm

/-- Single-term lower bound for the double sum in `amiLowerBound`
(`Section IV-C`, `main.tex:926`). -/
theorem amiLowerBoundGamma_prod_le_sum (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) (m p : Fin J → Fin M) :
    ∏ k : Fin K, amiLowerBoundGamma S N0 m p k ≤
      ∑ m' : Fin J → Fin M, ∑ p' : Fin J → Fin M,
        ∏ k : Fin K, amiLowerBoundGamma S N0 m' p' k := by
  have hnn : ∀ m' p', 0 ≤ ∏ k : Fin K, amiLowerBoundGamma S N0 m' p' k := fun m' p' ↦
    Finset.prod_nonneg fun k _ ↦ by
      rw [amiLowerBoundGamma_def]
      exact Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (by positivity)
  exact (Finset.single_le_sum (fun p' _ ↦ hnn m p') (Finset.mem_univ p)).trans
    (Finset.single_le_sum (fun m' _ ↦ Finset.sum_nonneg fun p' _ ↦ hnn m' p') (Finset.mem_univ m))

/-- Literal Eq. (`MIPEP`) bound (`Section IV-C`, `main.tex:926`): the scaled product
`(M^J)⁻¹ * ∏_k γ_{k,m,p}` is bounded above by the full double sum. -/
theorem amiLowerBoundGamma_prod_div_le_sum (S : ScmaCodebookSystem K J N M)
    (hM : 1 ≤ M) {N0 : ℝ} (hN0 : 0 < N0) (m p : Fin J → Fin M) :
    ((M ^ J : ℕ) : ℝ)⁻¹ * ∏ k : Fin K, amiLowerBoundGamma S N0 m p k ≤
      ∑ m' : Fin J → Fin M, ∑ p' : Fin J → Fin M,
        ∏ k : Fin K, amiLowerBoundGamma S N0 m' p' k := by
  have hMJ : (1 : ℝ) ≤ ((M ^ J : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow J M hM
  have hnn : 0 ≤ ∏ k : Fin K, amiLowerBoundGamma S N0 m p k :=
    Finset.prod_nonneg fun k _ ↦ by
      rw [amiLowerBoundGamma_def]
      exact Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (by positivity)
  calc ((M ^ J : ℕ) : ℝ)⁻¹ * ∏ k : Fin K, amiLowerBoundGamma S N0 m p k
      ≤ 1 * ∏ k : Fin K, amiLowerBoundGamma S N0 m p k :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hMJ) hnn
    _ = ∏ k : Fin K, amiLowerBoundGamma S N0 m p k := one_mul _
    _ ≤ _ := amiLowerBoundGamma_prod_le_sum S hN0 m p

private lemma prod_amiLowerBoundGamma_eq_active (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (m p : Fin J → Fin M) :
    ∏ k : Fin K, amiLowerBoundGamma S N0 m p k =
      ∏ q ∈ S.pairActiveCoords m p, (1 + S.pairElemDist m p q / (4 * N0))⁻¹ := by
  have h1 : ∏ k : Fin K, amiLowerBoundGamma S N0 m p k =
      ∏ q : Fin K × Bool, (1 + S.pairElemDist m p q / (4 * N0))⁻¹ := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [amiLowerBoundGamma_def]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [ScmaCodebookSystem.pairElemDist_def]
  rw [h1]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
  rw [S.pairElemDist_eq_zero_of_notMem_pairActiveCoords hq, zero_div, add_zero, inv_one]

/-- Exact high-SNR (`N_0 → 0⁺`) scaling of each SSD-SCMA pairwise AMI lower-bound product. -/
theorem tendsto_prod_amiLowerBoundGamma_div_pow (S : ScmaCodebookSystem K J N M)
    (m p : Fin J → Fin M) :
    Tendsto
      (fun N0 : ℝ ↦ (∏ k : Fin K, amiLowerBoundGamma S N0 m p k) /
        (4 * N0) ^ S.pairDiversityOrder m p)
      (𝓝[>] 0)
      (𝓝 ((∏ q ∈ S.pairActiveCoords m p, S.pairElemDist m p q)⁻¹)) := by
  set η := S.pairActiveCoords m p
  have hlim : Tendsto (fun N0 : ℝ ↦ ∏ q ∈ η, (4 * N0 + S.pairElemDist m p q)⁻¹)
      (𝓝[>] 0) (𝓝 (∏ q ∈ η, (S.pairElemDist m p q)⁻¹)) := by
    refine tendsto_finsetProd η fun q hq ↦ ?_
    have hτ : 0 < S.pairElemDist m p q := S.pairElemDist_pos_of_mem_pairActiveCoords hq
    have hcont : ContinuousAt (fun N0 : ℝ ↦ (4 * N0 + S.pairElemDist m p q)⁻¹) 0 :=
      ContinuousAt.inv₀ ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
        (by linarith)
    simpa only [mul_zero, zero_add] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hcont.tendsto
  rw [Finset.prod_inv_distrib] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
  rw [prod_amiLowerBoundGamma_eq_active, ScmaCodebookSystem.pairDiversityOrder_def,
    show (4 * N0) ^ η.card = ∏ _q ∈ η, (4 * N0) from (Finset.prod_const _).symm,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun _ _ ↦ by field_simp [hN0.ne']

/-- Sum of reciprocal active product distances over minimum-diversity off-diagonal pairs
(`Section IV-C`). -/
def ScmaCodebookSystem.dominantInvProdDistSum (S : ScmaCodebookSystem K J N M) : ℝ :=
  ∑ q ∈ (Finset.univ : Finset (Fin J → Fin M)).offDiag.filter
      (fun q ↦ S.pairDiversityOrder q.1 q.2 = S.systemDiversityOrder),
    (∏ p ∈ S.pairActiveCoords q.1 q.2, S.pairElemDist q.1 q.2 p)⁻¹

/-- Definitional unfolding of `ScmaCodebookSystem.dominantInvProdDistSum`. -/
theorem ScmaCodebookSystem.dominantInvProdDistSum_def (S : ScmaCodebookSystem K J N M) :
    S.dominantInvProdDistSum =
      ∑ q ∈ (Finset.univ : Finset (Fin J → Fin M)).offDiag.filter
          (fun q ↦ S.pairDiversityOrder q.1 q.2 = S.systemDiversityOrder),
        (∏ p ∈ S.pairActiveCoords q.1 q.2, S.pairElemDist q.1 q.2 p)⁻¹ := by rfl

/-- High-SNR (`N_0 → 0⁺`) asymptotic limit of `amiLBOffDiagSum S N0 / (4 * N0) ^ G_d` equals
`S.dominantInvProdDistSum` (`Section IV-C`). -/
theorem tendsto_amiLBOffDiagSum_div_pow (S : ScmaCodebookSystem K J N M) :
    Tendsto (fun N0 : ℝ ↦ amiLBOffDiagSum S N0 / (4 * N0) ^ S.systemDiversityOrder)
      (𝓝[>] 0) (𝓝 S.dominantInvProdDistSum) := by
  have h := tendsto_sum_offDiag_div_pow
    (fun N0 m p ↦ ∏ k : Fin K, amiLowerBoundGamma S N0 m p k)
    (fun m p ↦ S.pairDiversityOrder m p)
    (fun m p ↦ (∏ q ∈ S.pairActiveCoords m p, S.pairElemDist m p q)⁻¹)
    S.systemDiversityOrder
    (fun q hq ↦ S.systemDiversityOrder_le_pairDiversityOrder (Finset.mem_offDiag.mp hq).2.2)
    (fun q _ ↦ tendsto_prod_amiLowerBoundGamma_div_pow S q.1 q.2)
  rw [← ScmaCodebookSystem.dominantInvProdDistSum_def] at h
  exact h.congr fun N0 ↦ by rw [amiLBOffDiagSum_def, sum_offDiag_eq_sum_erase]

/-- Section IV-C high-SNR comparison: between two SSD-SCMA codebooks with equal system diversity
order, strictly smaller `dominantInvProdDistSum` yields strictly larger `amiLowerBound` for all
sufficiently small `N_0 > 0`. -/
theorem amiLowerBound_lt_of_dominantInvProdDistSum_lt
    {S₁ S₂ : ScmaCodebookSystem K J N M} (hM : 1 ≤ M)
    (hG : S₁.systemDiversityOrder = S₂.systemDiversityOrder)
    (hdom : S₁.dominantInvProdDistSum < S₂.dominantInvProdDistSum) :
    ∀ᶠ N0 in 𝓝[>] (0 : ℝ), amiLowerBound S₂ N0 < amiLowerBound S₁ N0 := by
  have h1 := tendsto_amiLBOffDiagSum_div_pow S₁
  have h2 := tendsto_amiLBOffDiagSum_div_pow S₂
  rw [← hG] at h2
  filter_upwards [self_mem_nhdsWithin, eventually_lt_of_tendsto_lt hdom h1 h2] with
    N0 (hN0 : 0 < N0) hdiv
  have hpow : 0 < (4 * N0) ^ S₁.systemDiversityOrder := by positivity
  have hoff : amiLBOffDiagSum S₁ N0 < amiLBOffDiagSum S₂ N0 := by
    have := mul_lt_mul_of_pos_right hdiv hpow
    rwa [div_mul_cancel₀ _ hpow.ne', div_mul_cancel₀ _ hpow.ne'] at this
  have hoff_nn : 0 ≤ amiLBOffDiagSum S₁ N0 := by
    rw [amiLBOffDiagSum_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
      rw [amiLowerBoundGamma_def]
      exact Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (by positivity)
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  rw [amiLowerBound_eq_const_sub_log_offDiag, amiLowerBound_eq_const_sub_log_offDiag]
  exact sub_lt_sub_left (div_lt_div_of_pos_right
    (Real.log_lt_log (by linarith) (by linarith)) (Real.log_pos one_lt_two)) _

/-! #### Remark 4: C-SCMA High-SNR Asymptotic Relationship -/

/-- Off-diagonal sum in `cscmaAmiLowerBound` (`Remark 4`, `main.tex:933`). -/
def cscmaAmiLBOffDiagSum (S : ScmaCodebookSystem K J N M) (N0 : ℝ) : ℝ :=
  ∑ m : Fin J → Fin M, ∑ p ∈ Finset.univ.erase m,
    ∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k

/-- Definitional unfolding of `cscmaAmiLBOffDiagSum`. -/
theorem cscmaAmiLBOffDiagSum_def (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    cscmaAmiLBOffDiagSum S N0 =
      ∑ m : Fin J → Fin M, ∑ p ∈ Finset.univ.erase m,
        ∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k := by rfl

/-- Separation of the diagonal `M^J` term and off-diagonal terms in `cscmaAmiLowerBound`. -/
theorem cscmaAmiLowerBound_eq_const_sub_log_offDiag (S : ScmaCodebookSystem K J N M) (N0 : ℝ) :
    cscmaAmiLowerBound S N0 =
      2 * J * (Real.log M / Real.log 2) - K * ((Real.log 2)⁻¹ - 1) -
        Real.log ((M ^ J : ℕ) + cscmaAmiLBOffDiagSum S N0) / Real.log 2 := by
  rw [cscmaAmiLowerBound_def, cscmaAmiLBOffDiagSum_def]
  have hterm : ∀ m : Fin J → Fin M, ∑ p : Fin J → Fin M,
      ∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k =
      1 + ∑ p ∈ Finset.univ.erase m, ∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k := fun m ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    simp [cscmaAmiLowerBoundGamma_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Sum of reciprocal complex product distances over minimum C-SCMA diversity off-diagonal pairs
(`Remark 4`, `main.tex:933`). -/
def ScmaCodebookSystem.cscmaDominantInvProdDistSum (S : ScmaCodebookSystem K J N M) : ℝ :=
  ∑ q ∈ (Finset.univ : Finset (Fin J → Fin M)).offDiag.filter
      (fun q ↦ S.cscmaPairDiversityOrder q.1 q.2 = S.cscmaSystemDiversityOrder),
    (∏ k ∈ S.cscmaPairActiveCoords q.1 q.2,
      ‖S.superimposedComplex q.1 k - S.superimposedComplex q.2 k‖ ^ 2)⁻¹

/-- Definitional unfolding of `ScmaCodebookSystem.cscmaDominantInvProdDistSum`. -/
theorem ScmaCodebookSystem.cscmaDominantInvProdDistSum_def (S : ScmaCodebookSystem K J N M) :
    S.cscmaDominantInvProdDistSum =
      ∑ q ∈ (Finset.univ : Finset (Fin J → Fin M)).offDiag.filter
          (fun q ↦ S.cscmaPairDiversityOrder q.1 q.2 = S.cscmaSystemDiversityOrder),
        (∏ k ∈ S.cscmaPairActiveCoords q.1 q.2,
          ‖S.superimposedComplex q.1 k - S.superimposedComplex q.2 k‖ ^ 2)⁻¹ := by rfl

private lemma prod_cscmaAmiLowerBoundGamma_eq_active (S : ScmaCodebookSystem K J N M) (N0 : ℝ)
    (m p : Fin J → Fin M) :
    ∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k =
      ∏ k ∈ S.cscmaPairActiveCoords m p,
        (1 + ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 / (4 * N0))⁻¹ := by
  simp_rw [cscmaAmiLowerBoundGamma_def]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  have heq : S.superimposedComplex m k = S.superimposedComplex p k := by
    simpa [ScmaCodebookSystem.mem_cscmaPairActiveCoords] using hk
  rw [heq, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, inv_one]

/-- Exact high-SNR (`N_0 → 0⁺`) scaling of each C-SCMA pairwise AMI lower-bound product
(`Remark 4`). -/
theorem tendsto_prod_cscmaAmiLowerBoundGamma_div_pow (S : ScmaCodebookSystem K J N M)
    (m p : Fin J → Fin M) :
    Tendsto
      (fun N0 : ℝ ↦ (∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k) /
        (4 * N0) ^ S.cscmaPairDiversityOrder m p)
      (𝓝[>] 0)
      (𝓝 ((∏ k ∈ S.cscmaPairActiveCoords m p,
        ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2)⁻¹)) := by
  set η := S.cscmaPairActiveCoords m p
  have hlim : Tendsto
      (fun N0 : ℝ ↦ ∏ k ∈ η,
        (4 * N0 + ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2)⁻¹)
      (𝓝[>] 0)
      (𝓝 (∏ k ∈ η, (‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2)⁻¹)) := by
    refine tendsto_finsetProd η fun k hk ↦ ?_
    have hpos : 0 < ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ((S.mem_cscmaPairActiveCoords m p k).mp hk)))
    have hcont : ContinuousAt
        (fun N0 : ℝ ↦
          (4 * N0 + ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2)⁻¹) 0 :=
      ContinuousAt.inv₀ ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
        (by linarith)
    simpa only [mul_zero, zero_add] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hcont.tendsto
  rw [Finset.prod_inv_distrib] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
  rw [prod_cscmaAmiLowerBoundGamma_eq_active, ScmaCodebookSystem.cscmaPairDiversityOrder_def,
    show (4 * N0) ^ η.card = ∏ _k ∈ η, (4 * N0) from (Finset.prod_const _).symm,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun _ _ ↦ by field_simp [hN0.ne']

/-- High-SNR (`N_0 → 0⁺`) asymptotic limit of `cscmaAmiLBOffDiagSum S N0 / (4 * N0) ^ G_d` equals
`S.cscmaDominantInvProdDistSum` (`Remark 4`). -/
theorem tendsto_cscmaAmiLBOffDiagSum_div_pow (S : ScmaCodebookSystem K J N M) :
    Tendsto (fun N0 : ℝ ↦ cscmaAmiLBOffDiagSum S N0 / (4 * N0) ^ S.cscmaSystemDiversityOrder)
      (𝓝[>] 0) (𝓝 S.cscmaDominantInvProdDistSum) := by
  have h := tendsto_sum_offDiag_div_pow
    (fun N0 m p ↦ ∏ k : Fin K, cscmaAmiLowerBoundGamma S N0 m p k)
    (fun m p ↦ S.cscmaPairDiversityOrder m p)
    (fun m p ↦ (∏ k ∈ S.cscmaPairActiveCoords m p,
      ‖S.superimposedComplex m k - S.superimposedComplex p k‖ ^ 2)⁻¹)
    S.cscmaSystemDiversityOrder
    (fun q hq ↦ S.cscmaSystemDiversityOrder_le_cscmaPairDiversityOrder
      (Finset.mem_offDiag.mp hq).2.2)
    (fun q _ ↦ tendsto_prod_cscmaAmiLowerBoundGamma_div_pow S q.1 q.2)
  rw [← ScmaCodebookSystem.cscmaDominantInvProdDistSum_def] at h
  exact h.congr fun N0 ↦ by rw [cscmaAmiLBOffDiagSum_def, sum_offDiag_eq_sum_erase]

/-- Remark 4 high-SNR comparison for C-SCMA: between two codebooks with equal C-SCMA system
diversity order, strictly smaller `cscmaDominantInvProdDistSum` yields strictly larger
`cscmaAmiLowerBound` for all sufficiently small `N_0 > 0`. -/
theorem cscmaAmiLowerBound_lt_of_cscmaDominantInvProdDistSum_lt
    {S₁ S₂ : ScmaCodebookSystem K J N M} (hM : 1 ≤ M)
    (hG : S₁.cscmaSystemDiversityOrder = S₂.cscmaSystemDiversityOrder)
    (hdom : S₁.cscmaDominantInvProdDistSum < S₂.cscmaDominantInvProdDistSum) :
    ∀ᶠ N0 in 𝓝[>] (0 : ℝ), cscmaAmiLowerBound S₂ N0 < cscmaAmiLowerBound S₁ N0 := by
  have h1 := tendsto_cscmaAmiLBOffDiagSum_div_pow S₁
  have h2 := tendsto_cscmaAmiLBOffDiagSum_div_pow S₂
  rw [← hG] at h2
  filter_upwards [self_mem_nhdsWithin, eventually_lt_of_tendsto_lt hdom h1 h2] with
    N0 (hN0 : 0 < N0) hdiv
  have hpow : 0 < (4 * N0) ^ S₁.cscmaSystemDiversityOrder := by positivity
  have hoff : cscmaAmiLBOffDiagSum S₁ N0 < cscmaAmiLBOffDiagSum S₂ N0 := by
    have := mul_lt_mul_of_pos_right hdiv hpow
    rwa [div_mul_cancel₀ _ hpow.ne', div_mul_cancel₀ _ hpow.ne'] at this
  have hoff_nn : 0 ≤ cscmaAmiLBOffDiagSum S₁ N0 := by
    rw [cscmaAmiLBOffDiagSum_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
      rw [cscmaAmiLowerBoundGamma_def]; exact inv_nonneg.mpr (by positivity)
  have hMJ : (0 : ℝ) < ((M ^ J : ℕ) : ℝ) := by positivity
  rw [cscmaAmiLowerBound_eq_const_sub_log_offDiag, cscmaAmiLowerBound_eq_const_sub_log_offDiag]
  exact sub_lt_sub_left (div_lt_div_of_pos_right
    (Real.log_lt_log (by linarith) (by linarith)) (Real.log_pos one_lt_two)) _

end AsymptoticEquivalence

end Papers.arxiv_2308_13330

end
