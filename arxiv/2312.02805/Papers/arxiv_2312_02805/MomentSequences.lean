module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2312_02805.PartitionTreeBijection
public import Papers.arxiv_2312_02805.ModelDefs

import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Sparse and Dense Limiting Moment Sequences and Empirical Partition Sums

Limiting sparse (`sparseMomentSeq`) and dense (`denseMomentSeq`) spectral moment sequences,
noncrossing-pairing decompositions, Remark 2.7 second-moment identity, sparse-to-dense convergence
`lam → ∞` (`Theorem 2.6(b)` ingredient), and finite-`N` kernel sums `empiricalPartitionSum`
(`arXiv:2312.02805v1`), proved under standard Lean axioms.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 2.1 (`\label{moments:zhu}`): `denseMomentSeq`.
* Section 2.2 (`\label{pap1-limitingmomentexpression}`, Remark 2.7, Theorem 2.6(b)):
  `sparseMomentSeq`, `sparseMomentSeq_two`, `tendsto_sparseMomentSeq_atTop`.
* Section 3.1 (`\label{pap1-expectedmoments}`, `\label{pap1-integrability}`):
  `empiricalPartitionSum`, `abs_empiricalPartitionSum_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_02805

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology
/-! ### 2. Sparse and dense limiting moment sequences -/

/-- Limiting `k`-th spectral moment sequence `m_k(μ_λ)` in the sparse regime. -/
def sparseMomentSeq (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1
  else if Odd k then 0
  else ∑ π ∈ specialSymmetricFinset k,
    lam ^ (((gammaPi π).parts.card : ℤ) - 1 - ((k / 2 : ℕ) : ℤ)) *
      ierHomDensity (partitionGraph π) f μ_w

theorem sparseMomentSeq_def (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) (k : ℕ) :
    sparseMomentSeq f μ_w lam k =
      (if k = 0 then 1
       else if Odd k then 0
       else ∑ π ∈ specialSymmetricFinset k,
         lam ^ (((gammaPi π).parts.card : ℤ) - 1 - ((k / 2 : ℕ) : ℤ)) *
           ierHomDensity (partitionGraph π) f μ_w) := by rfl

@[simp]
theorem sparseMomentSeq_zero (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) :
    sparseMomentSeq f μ_w lam 0 = 1 := by simp [sparseMomentSeq_def]

/-- Odd moments in `sparseMomentSeq` vanish identically. -/
theorem sparseMomentSeq_of_odd (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) {k : ℕ}
    (hk : Odd k) : sparseMomentSeq f μ_w lam k = 0 := by
  have hk0 : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
  simp [sparseMomentSeq_def, hk0, hk]

private lemma card_parts_le_half_of_mem_specialSymmetricFinset {m : ℕ}
    {π : Finpartition (univ : Finset (Fin (2 * m)))}
    (hπ : π ∈ specialSymmetricFinset (2 * m)) : #π.parts ≤ m := by
  have hev := ((isSpecialSymmetricPartition_def π).mp (mem_specialSymmetricFinset.mp hπ)).1
  have hsum : 2 * #π.parts ≤ 2 * m := calc
    2 * #π.parts = ∑ _V ∈ π.parts, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ V ∈ π.parts, #V := sum_le_sum fun V hV ↦ by
      obtain ⟨r, hr⟩ := hev V hV; have := (π.nonempty_of_mem_parts hV).card_pos; omega
    _ = 2 * m := by rw [π.sum_card_parts, card_univ, Fintype.card_fin]
  omega

private lemma card_gammaPi_parts_mem_Icc {m : ℕ} (hm : 0 < m)
    {π : Finpartition (univ : Finset (Fin (2 * m)))}
    (hπ : π ∈ specialSymmetricFinset (2 * m)) :
    (gammaPi π).parts.card ∈ Finset.Icc 2 (m + 1) := by
  have hk : 0 < 2 * m := by omega
  rw [card_gammaPi_parts hk hπ, Finset.mem_Icc]
  have hpos : 0 < #π.parts := Finset.card_pos.mpr
    (let ⟨V, hV, _⟩ := π.exists_mem (mem_univ ⟨0, hk⟩); ⟨V, hV⟩)
  have := card_parts_le_half_of_mem_specialSymmetricFinset hπ; omega

/-- Grouped block-count expansion of `sparseMomentSeq f μ_w lam (2 * m)` over `l ∈ [2, m + 1]`. -/
theorem sparseMomentSeq_even_pos (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ)
    {m : ℕ} (hm : 0 < m) :
    sparseMomentSeq f μ_w lam (2 * m) =
      ∑ l ∈ Finset.Icc 2 (m + 1),
        ∑ π ∈ (specialSymmetricFinset (2 * m)).filter (fun π ↦ (gammaPi π).parts.card = l),
          lam ^ ((l : ℤ) - 1 - (m : ℤ)) * ierHomDensity (partitionGraph π) f μ_w := by
  rw [sparseMomentSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr (even_two_mul m)),
    Nat.mul_div_right m two_pos, ← Finset.sum_fiberwise_of_maps_to
      (g := fun π ↦ (gammaPi π).parts.card) (fun _ hπ ↦ card_gammaPi_parts_mem_Icc hm hπ)]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ hπ ↦ by rw [(mem_filter.mp hπ).2]

/-- Decomposition of `sparseMomentSeq f μ_w lam (2 * m)` into `NC_2(2 * m)` plus lower-order
`SS(2 * m) \ NC_2(2 * m)` contributions. -/
theorem sparseMomentSeq_even_eq_noncrossing_add (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ)
    (lam : ℝ) {m : ℕ} (hm : 0 < m) :
    sparseMomentSeq f μ_w lam (2 * m) =
      (∑ π ∈ noncrossingPairingFinset (2 * m), ierHomDensity (partitionGraph π) f μ_w) +
        ∑ l ∈ Finset.Icc 2 m,
          ∑ π ∈ (specialSymmetricFinset (2 * m) \ noncrossingPairingFinset (2 * m)).filter
              (fun π ↦ (gammaPi π).parts.card = l),
            lam ^ ((l : ℤ) - 1 - (m : ℤ)) * ierHomDensity (partitionGraph π) f μ_w := by
  rw [sparseMomentSeq_even_pos f μ_w lam hm,
    show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    sum_insert (by simp : m + 1 ∉ Finset.Icc 2 m)]
  congr 1
  · have hfil : (specialSymmetricFinset (2 * m)).filter (fun π ↦ (gammaPi π).parts.card = m + 1) =
        noncrossingPairingFinset (2 * m) := by
      rw [← filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m]
      exact filter_congr fun π hπ ↦ by rw [card_gammaPi_parts (by omega) hπ]; omega
    rw [hfil]; refine sum_congr rfl fun _ _ ↦ ?_
    rw [show ((m + 1 : ℕ) : ℤ) - 1 - (m : ℤ) = 0 by push_cast; ring, zpow_zero, one_mul]
  · refine sum_congr rfl fun l hl ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext π; simp only [Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨fun ⟨hπ, hc⟩ ↦ ⟨⟨hπ, fun hnc ↦ ?_⟩, hc⟩, fun ⟨⟨hπ, _⟩, hc⟩ ↦ ⟨hπ, hc⟩⟩
    rw [← filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m] at hnc
    have := (mem_filter.mp hnc).2; have := card_gammaPi_parts (by omega) hπ
    have := (Finset.mem_Icc.mp hl).2; omega

theorem noncrossingPairingFinset_two_eq_singleton :
    noncrossingPairingFinset 2 = {(⊤ : Finpartition (univ : Finset (Fin 2)))} := by
  have hmem : (⊤ : Finpartition (univ : Finset (Fin 2))) ∈ noncrossingPairingFinset 2 := by
    rw [mem_noncrossingPairingFinset]
    refine ⟨Finpartition.isNoncrossing_top, Finpartition.isPairing_iff.mpr fun V hV ↦ ?_⟩
    rw [Finpartition.parts_top (by decide : (univ : Finset (Fin 2)) ≠ ⊥), mem_singleton] at hV
    subst hV; decide
  have hc : #(noncrossingPairingFinset 2) = 1 := by
    simpa [catalan_one] using card_noncrossingPairingFinset 1
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by rw [hc, card_singleton])).symm

theorem specialSymmetricFinset_two_eq_singleton :
    specialSymmetricFinset 2 = {(⊤ : Finpartition (univ : Finset (Fin 2)))} := by
  have htop_ss : (⊤ : Finpartition (univ : Finset (Fin 2))) ∈ specialSymmetricFinset 2 := by
    have h := noncrossingPairingFinset_two_eq_singleton ▸ mem_singleton_self ⊤
    rw [show (2 : ℕ) = 2 * 1 by rfl,
      ← filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset 1] at h
    exact (mem_filter.mp h).1
  ext π; rw [mem_singleton]; refine ⟨fun hπ ↦ ?_, fun h ↦ h ▸ htop_ss⟩
  have hle := card_parts_le_half_of_mem_specialSymmetricFinset (m := 1) hπ
  have hpos : 0 < #π.parts := Finset.card_pos.mpr
    (let ⟨V, hV, _⟩ := π.exists_mem (mem_univ (0 : Fin 2)); ⟨V, hV⟩)
  obtain ⟨V, hV⟩ := Finset.card_eq_one.mp (by omega : #π.parts = 1)
  apply Finpartition.ext
  rw [hV, Finpartition.parts_top (by decide : (univ : Finset (Fin 2)) ≠ ⊥)]
  congr 1; have hsup := π.sup_parts; rwa [hV, sup_singleton, id_eq] at hsup

/-- Remark 2.7: the second sparse limiting moment equals `∫ ∫ f(x, y) dμ_w(y) dμ_w(x)`. -/
theorem sparseMomentSeq_two {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f) {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (lam : ℝ) :
    sparseMomentSeq f μ_w lam 2 =
      ∫ x, ∫ y, f x y ∂(μ_w : Measure ℝ) ∂(μ_w : Measure ℝ) := by
  have hm1 := sparseMomentSeq_even_eq_noncrossing_add f μ_w lam Nat.one_pos
  rw [show 2 * 1 = 2 by rfl, show (Finset.Icc 2 1 : Finset ℕ) = ∅ by decide, sum_empty, add_zero,
    noncrossingPairingFinset_two_eq_singleton, sum_singleton] at hm1
  rw [hm1]
  let π₀ : Finpartition (univ : Finset (Fin 2)) := ⊤
  have hss : π₀ ∈ specialSymmetricFinset 2 :=
    specialSymmetricFinset_two_eq_singleton ▸ mem_singleton_self ⊤
  have hcardV : Fintype.card (gammaPi π₀).parts = 2 := by
    rw [Fintype.card_coe, card_gammaPi_parts two_pos hss,
      Finpartition.parts_top (by decide : (univ : Finset (Fin 2)) ≠ ⊥), card_singleton]
  let eV : (gammaPi π₀).parts ≃ Fin 2 := Fintype.equivFinOfCardEq hcardV
  have hadj : ∀ u v : (gammaPi π₀).parts, (partitionGraph π₀).Adj u v ↔ u ≠ v := fun u v ↦ by
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    have hce := (isTree_partitionGraph two_pos hss).card_edgeFinset
    rw [hcardV] at hce
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #(partitionGraph π₀).edgeFinset)
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (partitionGraph π₀).Adj a b := SimpleGraph.mem_edgeFinset.mp he
      have hsub (x : (gammaPi π₀).parts) : x = a ∨ x = b := by
        have hx := (eV x).isLt; have ha := (eV a).isLt; have hb := (eV b).isLt
        have hne' : (eV a).val ≠ (eV b).val := fun h ↦ hab.ne (eV.injective (Fin.ext h))
        by_cases hxa : (eV x).val = (eV a).val
        · exact Or.inl (eV.injective (Fin.ext hxa))
        · exact Or.inr (eV.injective (Fin.ext (by omega)))
      rcases hsub u with rfl | rfl <;> rcases hsub v with rfl | rfl
      · exact absurd rfl hne
      · exact hab
      · exact hab.symm
      · exact absurd rfl hne
  let iso : partitionGraph π₀ ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := eV
      map_rel_iff' := fun {u v} ↦ by
        rw [SimpleGraph.top_adj, hadj, eV.injective.ne_iff] }
  rw [ierHomDensity_congr_equiv iso, ierHomDensity_def,
    show (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} by decide]
  simp_rw [Finset.prod_singleton, Sym2.lift_mk]
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      (Measure.pi fun _ : Fin 2 ↦ (μ_w : Measure ℝ))
      ((μ_w : Measure ℝ).prod (μ_w : Measure ℝ)) :=
    measurePreserving_finTwoArrow (μ_w : Measure ℝ)
  have hae1 : ∀ᵐ x : ℝ ∂(μ_w : Measure ℝ), 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 by ext; simp]; exact hμ
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂((μ_w : Measure ℝ).prod (μ_w : Measure ℝ)), 0 ≤ p.1 ∧ 0 ≤ p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ici.prod measurableSet_Ici)).mpr
      (hae1.mono fun _ hx ↦ hae1.mono fun _ hy ↦ ⟨hx, hy⟩)
  have hcongr : ∫ x : Fin 2 → ℝ, (f (x 0) (x 1) + f (x 1) (x 0)) / 2
        ∂(Measure.pi fun _ : Fin 2 ↦ (μ_w : Measure ℝ)) =
      ∫ p : ℝ × ℝ, f p.1 p.2 ∂((μ_w : Measure ℝ).prod (μ_w : Measure ℝ)) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae ((hmp.quasiMeasurePreserving.ae hae2).mono fun x ⟨hx0, hx1⟩ ↦ ?_)
    have hx0' : 0 ≤ x 0 := by simpa using hx0
    have hx1' : 0 ≤ x 1 := by simpa using hx1
    simp only [MeasurableEquiv.finTwoArrow_apply, hf.symm hx0' hx1']; ring
  rw [hcongr]
  obtain ⟨C_f, _, hC⟩ := hf.exists_pos_bound
  let fC : ℝ × ℝ → ℝ := fun p ↦ f (max p.1 0) (max p.2 0)
  have hfC_cont : Continuous fC :=
    hf.continuousOn.comp_continuous ((continuous_fst.max continuous_const).prodMk
      (continuous_snd.max continuous_const)) fun p ↦ ⟨le_max_right _ _, le_max_right _ _⟩
  have hfC_int : Integrable fC ((μ_w : Measure ℝ).prod (μ_w : Measure ℝ)) :=
    Integrable.of_bound hfC_cont.measurable.aestronglyMeasurable C_f
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg (le_max_right _ _) (le_max_right _ _))]
        exact hC (le_max_right _ _) (le_max_right _ _))
  have hfeq : (fun p : ℝ × ℝ ↦ f p.1 p.2) =ᵐ[(μ_w : Measure ℝ).prod (μ_w : Measure ℝ)] fC :=
    hae2.mono fun p ⟨h1, h2⟩ ↦ by dsimp only [fC]; rw [max_eq_left h1, max_eq_left h2]
  rw [integral_congr_ae hfeq, MeasureTheory.integral_prod fC hfC_int]
  exact integral_congr_ae (hae1.mono fun x hx ↦ integral_congr_ae (hae1.mono fun y hy ↦ by
    dsimp only [fC]; rw [max_eq_left hx, max_eq_left hy]))

/-- Limiting `k`-th spectral moment sequence `m_k(μ_f)` in the dense regime. -/
def denseMomentSeq (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (k : ℕ) : ℝ :=
  if Odd k then 0 else ∑ π ∈ noncrossingPairingFinset k, ierHomDensity (partitionGraph π) f μ_w

theorem denseMomentSeq_def (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (k : ℕ) :
    denseMomentSeq f μ_w k =
      (if Odd k then 0
       else ∑ π ∈ noncrossingPairingFinset k, ierHomDensity (partitionGraph π) f μ_w) := by rfl

@[simp]
theorem denseMomentSeq_zero (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) :
    denseMomentSeq f μ_w 0 = 1 := by
  rw [denseMomentSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬ Odd 0)]
  have hmem : (⊥ : Finpartition (univ : Finset (Fin 0))) ∈ noncrossingPairingFinset 0 := by
    rw [mem_noncrossingPairingFinset]
    exact ⟨Finpartition.isNoncrossing_bot, Finpartition.isPairing_iff.mpr fun B hB ↦
      ((⊥ : Finpartition (univ : Finset (Fin 0))).nonempty_of_mem_parts hB).elim fun x _ ↦ x.elim0⟩
  have hc : #(noncrossingPairingFinset 0) = 1 := by
    simpa [catalan_zero] using card_noncrossingPairingFinset 0
  have hnc0 : noncrossingPairingFinset 0 = {⊥} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by rw [hc, card_singleton])).symm
  rw [hnc0, sum_singleton, show partitionGraph (⊥ : Finpartition (univ : Finset (Fin 0))) = ⊥ by
    ext U _; exact ((gammaPi _).nonempty_of_mem_parts U.2).elim fun x _ ↦ x.elim0,
    ierHomDensity_bot]

/-- Odd moments in `denseMomentSeq` vanish identically. -/
theorem denseMomentSeq_of_odd (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) {k : ℕ} (hk : Odd k) :
    denseMomentSeq f μ_w k = 0 := by simp [denseMomentSeq_def, hk]

/-- Even moments `denseMomentSeq f μ_w (2 * m)` sum `ierHomDensity` over `NC_2(2 * m)`. -/
theorem denseMomentSeq_two_mul (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (m : ℕ) :
    denseMomentSeq f μ_w (2 * m) =
      ∑ π ∈ noncrossingPairingFinset (2 * m), ierHomDensity (partitionGraph π) f μ_w := by
  rw [denseMomentSeq_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr (even_two_mul m))]

/-- As `lam → ∞`, `sparseMomentSeq f μ_w lam k` converges to `denseMomentSeq f μ_w k` for every
`k : ℕ`. -/
theorem tendsto_sparseMomentSeq_atTop (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (k : ℕ) :
    Tendsto (fun lam : ℝ ↦ sparseMomentSeq f μ_w lam k) atTop (𝓝 (denseMomentSeq f μ_w k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [sparseMomentSeq_zero, denseMomentSeq_zero]; exact tendsto_const_nhds
  · rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
    · have hm_pos : 0 < m := by omega
      have hk2m : k = 2 * m := by omega
      subst hk2m
      simp_rw [sparseMomentSeq_even_eq_noncrossing_add f μ_w _ hm_pos, denseMomentSeq_two_mul]
      suffices hzero : Tendsto (fun lam : ℝ ↦ ∑ l ∈ Finset.Icc 2 m,
          ∑ π ∈ (specialSymmetricFinset (2 * m) \ noncrossingPairingFinset (2 * m)).filter
              (fun π ↦ (gammaPi π).parts.card = l),
            lam ^ ((l : ℤ) - 1 - (m : ℤ)) * ierHomDensity (partitionGraph π) f μ_w)
          atTop (𝓝 0) by simpa using tendsto_const_nhds.add hzero
      rw [← Finset.sum_const_zero (s := Finset.Icc 2 m)]
      refine tendsto_finsetSum (Finset.Icc 2 m) fun l hl ↦ ?_
      rw [← Finset.sum_const_zero]
      refine tendsto_finsetSum _ fun π _ ↦ ?_
      have hlm : l ≤ m := (Finset.mem_Icc.mp hl).2
      have hexp : (l : ℤ) - 1 - (m : ℤ) = -((m + 1 - l : ℕ) : ℤ) := by omega
      have hzpow : Tendsto (fun lam : ℝ ↦ lam ^ ((l : ℤ) - 1 - (m : ℤ))) atTop (𝓝 0) := by
        simp_rw [hexp, _root_.zpow_neg, zpow_natCast]
        exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : m + 1 - l ≠ 0))
      simpa using hzpow.mul_const (ierHomDensity (partitionGraph π) f μ_w)
    · simp_rw [sparseMomentSeq_of_odd f μ_w _ hodd, denseMomentSeq_of_odd f μ_w hodd]
      exact tendsto_const_nhds


/-! ### Finite-`N` empirical partition sums -/

/-- Finite-`N` normalized tuple-fiber kernel sum associated to `π` (`\mathcal{F}_{\gamma\pi}`). -/
def empiricalPartitionSum (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ) (N : ℕ) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) : ℝ :=
  (((N : ℝ) ^ (gammaPi π).parts.card))⁻¹ *
    ∑ idx ∈ tupleFiber N (gammaPi π),
      ∏ e ∈ (partitionGraph π).edgeFinset,
        Sym2.lift ⟨fun U W ↦
          (f (w N (idx (U.1.min' ((gammaPi π).nonempty_of_mem_parts U.2))))
            (w N (idx (W.1.min' ((gammaPi π).nonempty_of_mem_parts W.2)))) +
           f (w N (idx (W.1.min' ((gammaPi π).nonempty_of_mem_parts W.2))))
            (w N (idx (U.1.min' ((gammaPi π).nonempty_of_mem_parts U.2))))) / 2,
          fun _ _ ↦ by ring⟩ e

theorem empiricalPartitionSum_def (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ) (N : ℕ) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    empiricalPartitionSum f w N π =
      (((N : ℝ) ^ (gammaPi π).parts.card))⁻¹ *
        ∑ idx ∈ tupleFiber N (gammaPi π),
          ∏ e ∈ (partitionGraph π).edgeFinset,
            Sym2.lift ⟨fun U W ↦
              (f (w N (idx (U.1.min' ((gammaPi π).nonempty_of_mem_parts U.2))))
                (w N (idx (W.1.min' ((gammaPi π).nonempty_of_mem_parts W.2)))) +
               f (w N (idx (W.1.min' ((gammaPi π).nonempty_of_mem_parts W.2))))
                (w N (idx (U.1.min' ((gammaPi π).nonempty_of_mem_parts U.2))))) / 2,
              fun _ _ ↦ by ring⟩ e := by rfl

/-- On an `IsIERKernel` with non-negative vertex weights, the symmetrized factor in
`empiricalPartitionSum` simplifies directly to `f`. -/
theorem empiricalPartitionSum_eq_of_isIERKernel {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {N : ℕ} (hw : ∀ i : Fin N, 0 ≤ w N i) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    empiricalPartitionSum f w N π =
      (((N : ℝ) ^ (gammaPi π).parts.card))⁻¹ *
        ∑ idx ∈ tupleFiber N (gammaPi π),
          ∏ e ∈ (partitionGraph π).edgeFinset,
            Sym2.lift ⟨fun U W ↦
              f (w N (idx (U.1.min' ((gammaPi π).nonempty_of_mem_parts U.2))))
                (w N (idx (W.1.min' ((gammaPi π).nonempty_of_mem_parts W.2)))),
              fun _ _ ↦ hf.symm (hw _) (hw _)⟩ e := by
  rw [empiricalPartitionSum_def]; congr 1
  refine sum_congr rfl fun _ _ ↦ prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ _ _ => simp only [Sym2.lift_mk, hf.symm (hw _) (hw _)]; ring

/-- Uniform upper bound `|empiricalPartitionSum f w N π| ≤ C_f ^ #(partitionGraph π).edgeFinset`. -/
theorem abs_empiricalPartitionSum_le {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {N : ℕ} (hw : ∀ i : Fin N, 0 ≤ w N i)
    {C_f : ℝ} (hC0 : 0 ≤ C_f) (hC : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    |empiricalPartitionSum f w N π| ≤ C_f ^ (partitionGraph π).edgeFinset.card := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · rcases Nat.eq_zero_or_pos (gammaPi π).parts.card with hc0 | hc_pos
    · have hcard1 : #(tupleFiber 0 (gammaPi π)) = 1 := by
        rw [card_tupleFiber (N := 0) (gammaPi π), hc0]; rfl
      obtain ⟨idx₀, hidx₀⟩ := Finset.card_eq_one.mp hcard1
      have hedge0 : (partitionGraph π).edgeFinset = ∅ := by
        ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
        intro he; induction e using Sym2.ind with
        | _ u _ => exact absurd (Finset.card_pos.mpr ⟨u.1, u.2⟩) (by omega)
      simp [empiricalPartitionSum_def, hc0, hidx₀, hedge0]
    · simp [empiricalPartitionSum_def, zero_pow hc_pos.ne', hC0]
  · rw [empiricalPartitionSum_eq_of_isIERKernel hf hw, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((N : ℝ) ^ (gammaPi π).parts.card)⁻¹),
      abs_of_nonneg (sum_nonneg fun _ _ ↦ prod_nonneg fun e _ ↦ by
        induction e using Sym2.ind with | _ _ _ => exact hf.nonneg (hw _) (hw _))]
    have hcard_le : ((tupleFiber N (gammaPi π)).card : ℝ) ≤ (N : ℝ) ^ (gammaPi π).parts.card := by
      rw [card_tupleFiber]; exact_mod_cast Nat.descFactorial_le_pow N (gammaPi π).parts.card
    calc (((N : ℝ) ^ (gammaPi π).parts.card))⁻¹ * ∑ idx ∈ tupleFiber N (gammaPi π), _
        ≤ (((N : ℝ) ^ (gammaPi π).parts.card))⁻¹ *
            ∑ _idx ∈ tupleFiber N (gammaPi π), C_f ^ (partitionGraph π).edgeFinset.card := by
          gcongr with idx _
          calc ∏ e ∈ (partitionGraph π).edgeFinset, _
              ≤ ∏ _e ∈ (partitionGraph π).edgeFinset, C_f := by
                gcongr with e _
                · intro e₀ _; induction e₀ using Sym2.ind with
                  | _ _ _ => exact hf.nonneg (hw _) (hw _)
                · induction e using Sym2.ind with | _ _ _ => exact hC (hw _) (hw _)
            _ = C_f ^ (partitionGraph π).edgeFinset.card := prod_const C_f
      _ = (((N : ℝ) ^ (gammaPi π).parts.card))⁻¹ * ((tupleFiber N (gammaPi π)).card : ℝ) *
            C_f ^ (partitionGraph π).edgeFinset.card := by rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ 1 * C_f ^ (partitionGraph π).edgeFinset.card := by
          gcongr; rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hcard_le
      _ = C_f ^ (partitionGraph π).edgeFinset.card := one_mul _


end Papers.arxiv_2312_02805

end
