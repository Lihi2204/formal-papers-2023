module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Csaba Sándor, Quan-Hui
   Yang, "On a problem of Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2301.11148, https://arxiv.org/abs/2301.11148, DOI: https://doi.org/10.5802/crmath.530.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumberTheory.AsymptoticBasis.BinaryPowerBasis

/-!
# Truncated Dyadic Sums, Parity, and Binary Complement Summand Rigidity

This module develops truncated dyadic sums `Papers.arxiv_2301_11148.binaryTruncSum` and binary
complement summand rigidity on top of `Set.binaryPowerBasis` and `Nat.bitSupport`
(`PaperLib.NumberTheory.AsymptoticBasis`), supporting the proofs of Theorems 1.2 and 1.3 in
`main.tex` (`\label{thm1}`, `\label{thm2}`).

## Main declarations

- `Papers.arxiv_2301_11148.even_of_mem_binaryPowerBasis_of_zero_notMem`,
  `Papers.arxiv_2301_11148.zero_mem_of_mem_binaryPowerBasis_of_odd`,
  `Papers.arxiv_2301_11148.odd_of_mem_binaryPowerBasis_iff_zero_mem`: parity characterizations of
  `Set.binaryPowerBasis W` via `0 ∈ W`.
- `Papers.arxiv_2301_11148.binaryTruncSum`, `Papers.arxiv_2301_11148.binaryTruncSum_def`,
  `Papers.arxiv_2301_11148.binaryTruncSum_eq_sum_filter`,
  `Papers.arxiv_2301_11148.coe_bitSupport_binaryTruncSum`,
  `Papers.arxiv_2301_11148.binaryTruncSum_lt_two_pow_succ`,
  `Papers.arxiv_2301_11148.binaryTruncSum_mem_binaryPowerBasis`,
  `Papers.arxiv_2301_11148.binaryTruncSum_modEq_of_le`: decidability-free truncated dyadic sums
  `∑ v ∈ [0, T], 1_W(v) 2 ^ v`, their binary bit supports, interval upper bounds, basis membership,
  and modular truncation modulo `2 ^ M`.
- `Papers.arxiv_2301_11148.add_sum_binaryTruncSum_erase_mem_nsmul_iUnion`: membership of the
  binary complement test sum `a + ∑ j ≠ i₀, binaryTruncSum (W j) T` in
  `h • (⋃ i, (W i).binaryPowerBasis)`.
- `Papers.arxiv_2301_11148.exists_eq_of_sum_eq_add_binaryTruncSum_compl`: binary complement
  summand rigidity (`b r₀ = a` whenever `∑ r, b r` equals the complement test sum and every
  `m ≠ i₀` is hit by some summand `b r ∈ (W m).binaryPowerBasis`).

## Source correspondence

Corresponds to the binary complement test-sum construction and uniqueness argument shared by
Section 3 (`Proof of Theorem \ref{thm1}`, lines 167–191) and Section 4
(`Proof of Theorem \ref{thm2}`, lines 200–235) of `main.tex`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2301_11148

private lemma sum_two_pow_inj {F₁ F₂ : Finset ℕ}
    (h : ∑ v ∈ F₁, 2 ^ v = ∑ v ∈ F₂, 2 ^ v) : F₁ = F₂ := by
  simpa only [Nat.bitSupport_sum_two_pow] using congrArg Nat.bitSupport h

/-! ### 1. Parity of binary power basis elements -/

/-- A natural number `n` is odd if and only if `0 ∈ n.bitSupport`. -/
theorem odd_iff_zero_mem_bitSupport {n : ℕ} : Odd n ↔ 0 ∈ n.bitSupport := by
  rw [Nat.mem_bitSupport_iff, Nat.testBit_zero, Nat.odd_iff]
  simp

/-- If `0 ∉ W`, then every element of `W.binaryPowerBasis` is even. -/
theorem even_of_mem_binaryPowerBasis_of_zero_notMem {W : Set ℕ} (h0 : 0 ∉ W) {a : ℕ}
    (ha : a ∈ W.binaryPowerBasis) : Even a := by
  rw [← Nat.not_odd_iff_even, odd_iff_zero_mem_bitSupport]
  exact fun hmem ↦ h0 (Set.bitSupport_subset_of_mem_binaryPowerBasis ha hmem)

/-- Any odd element of `W.binaryPowerBasis` forces `0 ∈ W`. -/
theorem zero_mem_of_mem_binaryPowerBasis_of_odd {W : Set ℕ} {a : ℕ}
    (ha : a ∈ W.binaryPowerBasis) (hodd : Odd a) : 0 ∈ W := by
  by_contra h0
  exact (Nat.not_even_iff_odd.mpr hodd) (even_of_mem_binaryPowerBasis_of_zero_notMem h0 ha)

/-- `W.binaryPowerBasis` contains an odd integer if and only if `0 ∈ W`. -/
theorem odd_of_mem_binaryPowerBasis_iff_zero_mem {W : Set ℕ} :
    (∃ a ∈ W.binaryPowerBasis, Odd a) ↔ 0 ∈ W := by
  refine ⟨fun ⟨a, ha, hodd⟩ ↦ zero_mem_of_mem_binaryPowerBasis_of_odd ha hodd, fun h0 ↦ ?_⟩
  exact ⟨1, by simpa using Set.two_pow_mem_binaryPowerBasis h0, odd_one⟩

/-! ### 2. Decidability-free truncated dyadic sums -/

/-- Decidability-free truncated dyadic sum `∑ v ∈ [0, T], 1_W(v) 2 ^ v` for `W : Set ℕ` and
`T : ℕ`. -/
@[expose] noncomputable def binaryTruncSum (W : Set ℕ) (T : ℕ) : ℕ :=
  ∑ v ∈ Finset.Iic T, W.indicator (fun v ↦ 2 ^ v) v

/-- Definitional unfolding of `Papers.«arxiv-2301.11148».binaryTruncSum`. -/
theorem binaryTruncSum_def (W : Set ℕ) (T : ℕ) :
    binaryTruncSum W T = ∑ v ∈ Finset.Iic T, W.indicator (fun v ↦ 2 ^ v) v :=
  rfl

/-- Filtered-finset formula for `binaryTruncSum` under `[DecidablePred (· ∈ W)]`. -/
theorem binaryTruncSum_eq_sum_filter (W : Set ℕ) (T : ℕ) [DecidablePred (· ∈ W)] :
    binaryTruncSum W T = ∑ v ∈ (Finset.Iic T).filter (· ∈ W), 2 ^ v := by
  rw [binaryTruncSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ W <;> simp [hv]

/-- Binary bit support of `binaryTruncSum W T` as a filtered finset. -/
theorem bitSupport_binaryTruncSum (W : Set ℕ) (T : ℕ) [DecidablePred (· ∈ W)] :
    (binaryTruncSum W T).bitSupport = (Finset.Iic T).filter (· ∈ W) := by
  rw [binaryTruncSum_eq_sum_filter, Nat.bitSupport_sum_two_pow]

/-- Decidability-free binary support identity for `binaryTruncSum W T`. -/
theorem coe_bitSupport_binaryTruncSum (W : Set ℕ) (T : ℕ) :
    ((binaryTruncSum W T).bitSupport : Set ℕ) = W ∩ Set.Iic T := by
  classical
  rw [bitSupport_binaryTruncSum]
  ext v
  simp [and_comm]

/-- `binaryTruncSum W T` is strictly less than `2 ^ (T + 1)`. -/
theorem binaryTruncSum_lt_two_pow_succ (W : Set ℕ) (T : ℕ) :
    binaryTruncSum W T < 2 ^ (T + 1) := by
  classical
  rw [binaryTruncSum_eq_sum_filter]
  exact Nat.sum_two_pow_lt_two_pow fun v hv ↦
    Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_filter.mp hv).1)

/-- Positivity characterization of `binaryTruncSum W T`. -/
theorem binaryTruncSum_pos_iff {W : Set ℕ} {T : ℕ} :
    0 < binaryTruncSum W T ↔ (W ∩ Set.Iic T).Nonempty := by
  classical
  rw [binaryTruncSum_eq_sum_filter]
  constructor
  · intro hpos
    obtain ⟨v, hv, -⟩ := Finset.sum_pos_iff.mp hpos
    rw [Finset.mem_filter, Finset.mem_Iic] at hv
    exact ⟨v, hv.2, hv.1⟩
  · rintro ⟨v, hvW, hvT⟩
    have hvmem : v ∈ (Finset.Iic T).filter (· ∈ W) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hvT, hvW⟩
    exact lt_of_lt_of_le (Nat.two_pow_pos v) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hvmem)

/-- Whenever `W ∩ [0, T]` is nonempty, `binaryTruncSum W T` belongs to `W.binaryPowerBasis`. -/
theorem binaryTruncSum_mem_binaryPowerBasis {W : Set ℕ} {T : ℕ}
    (hW : (W ∩ Set.Iic T).Nonempty) :
    binaryTruncSum W T ∈ W.binaryPowerBasis := by
  rw [Set.mem_binaryPowerBasis_iff, coe_bitSupport_binaryTruncSum]
  exact ⟨(binaryTruncSum_pos_iff.mpr hW).ne', Set.inter_subset_left⟩

/-- Modular truncation of `binaryTruncSum W T` modulo `2 ^ M` when `M ≤ T + 1`. -/
theorem binaryTruncSum_modEq_of_le (W : Set ℕ) {M T : ℕ} (hMT : M ≤ T + 1) :
    binaryTruncSum W T ≡ (∑ v ∈ Finset.range M, W.indicator (fun v ↦ 2 ^ v) v) [MOD 2 ^ M] := by
  classical
  rw [binaryTruncSum_eq_sum_filter]
  let F : Finset ℕ := (Finset.Iic T).filter (· ∈ W)
  have hmod_rem := Nat.sum_two_pow_mod_two_pow F M
  have hmod : (∑ v ∈ F, 2 ^ v) ≡ (∑ v ∈ F.filter (· < M), 2 ^ v) [MOD 2 ^ M] := by
    rw [Nat.ModEq, hmod_rem, Nat.mod_eq_of_lt]
    exact Nat.sum_two_pow_lt_two_pow fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hfilt : F.filter (· < M) = (Finset.range M).filter (· ∈ W) := by
    ext v
    simp only [F, Finset.mem_filter, Finset.mem_Iic, Finset.mem_range]
    exact ⟨fun ⟨⟨_, hvW⟩, hvM⟩ ↦ ⟨hvM, hvW⟩, fun ⟨hvM, hvW⟩ ↦ ⟨⟨by omega, hvW⟩, hvM⟩⟩
  rw [hfilt] at hmod
  have hrhs : ∑ v ∈ Finset.range M, W.indicator (fun v ↦ 2 ^ v) v =
      ∑ v ∈ (Finset.range M).filter (· ∈ W), 2 ^ v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ W <;> simp [hv]
  rwa [hrhs]

/-! ### 3. Binary complement test sums and summand rigidity -/

/-- **Binary complement test-sum membership.**
If `a ∈ (W i₀).binaryPowerBasis` and `(W j ∩ Set.Iic T).Nonempty` for every `j ≠ i₀`, then
`a + ∑ j ∈ Finset.univ.erase i₀, binaryTruncSum (W j) T` belongs to
`h • (⋃ i, (W i).binaryPowerBasis)`. -/
theorem add_sum_binaryTruncSum_erase_mem_nsmul_iUnion {h : ℕ} {W : Fin h → Set ℕ}
    {i₀ : Fin h} {a T : ℕ} (ha : a ∈ (W i₀).binaryPowerBasis)
    (hne : ∀ j : Fin h, j ≠ i₀ → (W j ∩ Set.Iic T).Nonempty) :
    a + ∑ j ∈ Finset.univ.erase i₀, binaryTruncSum (W j) T ∈
      h • (⋃ i, (W i).binaryPowerBasis) := by
  classical
  let g : Fin h → ℕ := fun j ↦ if j = i₀ then a else binaryTruncSum (W j) T
  have hg_mem : ∀ j : Fin h, g j ∈ ⋃ i, (W i).binaryPowerBasis := by
    intro j
    by_cases hj : j = i₀
    · simp only [g, hj, ↓reduceIte]
      exact Set.mem_iUnion.mpr ⟨i₀, ha⟩
    · simp only [g, hj, ↓reduceIte]
      exact Set.mem_iUnion.mpr ⟨j, binaryTruncSum_mem_binaryPowerBasis (hne j hj)⟩
  have hg_sum : ∑ j : Fin h, g j = a + ∑ j ∈ Finset.univ.erase i₀, binaryTruncSum (W j) T := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)]
    simp only [g, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_erase] at hj
    simp [hj.1]
  rw [← hg_sum]
  exact Set.sum_mem_nsmul hg_mem

private lemma not_notMem_image_of_sum_eq_add_binaryTruncSum_compl {h : ℕ} {W : Fin h → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) {i₀ : Fin h} {a T : ℕ}
    (hSa_ne : a.bitSupport.Nonempty) (hSaW : (a.bitSupport : Set ℕ) ⊆ W i₀)
    {b : Fin h → ℕ} {c : Fin h → Fin h}
    (hF_W : ∀ r : Fin h, ((b r).bitSupport : Set ℕ) ⊆ W (c r))
    (hF_T : ∀ r : Fin h, ((b r).bitSupport : Set ℕ) ⊆ Set.Iic T)
    (herase_sub_img : Finset.univ.erase i₀ ⊆ Finset.univ.image c)
    (hsum : ∑ r, b r = a + ∑ j ∈ Finset.univ.erase i₀, binaryTruncSum (W j) T)
    (hi₀ : i₀ ∉ Finset.univ.image c) : False := by
  classical
  let Sa : Finset ℕ := a.bitSupport
  let Ij : Fin h → Finset ℕ := fun j ↦ (Finset.Iic T).filter (· ∈ W j)
  let F : Fin h → Finset ℕ := fun r ↦ (b r).bitSupport
  have hIj_sum : ∀ j : Fin h, binaryTruncSum (W j) T = ∑ v ∈ Ij j, 2 ^ v :=
    fun j ↦ binaryTruncSum_eq_sum_filter (W j) T
  have hIj_W : ∀ j : Fin h, (Ij j : Set ℕ) ⊆ W j := fun j _ hx ↦ (Finset.mem_filter.mp hx).2
  have hF_sum : ∀ r : Fin h, ∑ u ∈ F r, 2 ^ u = b r := fun r ↦ Nat.sum_two_pow_bitSupport (b r)
  have hcr_ne : ∀ r : Fin h, c r ≠ i₀ := fun r hcr ↦
    hi₀ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hcr⟩)
  let fib : Fin h → Finset (Fin h) := fun m ↦ Finset.univ.filter (fun r ↦ c r = m)
  have hfib_pos : ∀ m ∈ Finset.univ.erase i₀, 1 ≤ (fib m).card := by
    intro m hm
    obtain ⟨r, -, hrm⟩ := Finset.mem_image.mp (herase_sub_img hm)
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrm⟩⟩
  have hmaps : ∀ r ∈ (Finset.univ : Finset (Fin h)), c r ∈ Finset.univ.erase i₀ :=
    fun r _ ↦ Finset.mem_erase.mpr ⟨hcr_ne r, Finset.mem_univ _⟩
  have hfib_sum : ∑ m ∈ Finset.univ.erase i₀, (fib m).card = h := by
    simpa [fib] using (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hd_sum : ∑ m ∈ Finset.univ.erase i₀, ((fib m).card - 1) = 1 := by
    have hadd : ∑ m ∈ Finset.univ.erase i₀, (((fib m).card - 1) + 1) =
        ∑ m ∈ Finset.univ.erase i₀, (fib m).card :=
      Finset.sum_congr rfl fun m hm ↦ Nat.sub_add_cancel (hfib_pos m hm)
    rw [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hfib_sum] at hadd
    have : 1 ≤ h := Fin.pos i₀
    omega
  obtain ⟨m₁, hm₁_mem, hm₁_pos⟩ :=
    Finset.sum_pos_iff.mp (by omega : 0 < ∑ m ∈ Finset.univ.erase i₀, ((fib m).card - 1))
  have hm₁_split := Finset.add_sum_erase (Finset.univ.erase i₀)
    (fun m ↦ (fib m).card - 1) hm₁_mem
  rw [hd_sum] at hm₁_split
  have hfib_m₁ : (fib m₁).card = 2 := by have := hfib_pos m₁ hm₁_mem; omega
  have herase_zero : ∑ m ∈ (Finset.univ.erase i₀).erase m₁, ((fib m).card - 1) = 0 := by omega
  have hfib_other : ∀ m ∈ Finset.univ.erase i₀, m ≠ m₁ → (fib m).card = 1 := by
    intro m hm hmne
    have h0 := Finset.sum_eq_zero_iff.mp herase_zero m (Finset.mem_erase.mpr ⟨hmne, hm⟩)
    have := hfib_pos m hm
    omega
  obtain ⟨r₁, r₂, hr₁₂, hfib_pair⟩ := Finset.card_eq_two.mp hfib_m₁
  have hr₁_mem : r₁ ∈ fib m₁ := hfib_pair ▸ Finset.mem_insert_self r₁ {r₂}
  have hcr₁ : c r₁ = m₁ := (Finset.mem_filter.mp hr₁_mem).2
  let Dm : Fin h → Finset ℕ := fun m ↦ Ij m \ (fib m).biUnion F
  have hDm_sub : ∀ m : Fin h, (fib m).biUnion F ⊆ Ij m := by
    intro m u hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨r, hr, hur⟩ := hu
    have hcr : c r = m := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Set.mem_Iic.mp (hF_T r hur)),
      hcr ▸ hF_W r hur⟩
  have hDm_W : ∀ m : Fin h, (Dm m : Set ℕ) ⊆ W m :=
    fun m ↦ (Finset.coe_subset.mpr Finset.sdiff_subset).trans (hIj_W m)
  have hfiber_b : ∀ m ∈ Finset.univ.erase i₀,
      (∑ r ∈ fib m, b r) + ∑ v ∈ Dm m, 2 ^ v =
        binaryTruncSum (W m) T + if m = m₁ then ∑ v ∈ F r₁ ∩ F r₂, 2 ^ v else 0 := by
    intro m hm
    by_cases hmm₁ : m = m₁
    · subst hmm₁
      simp only [↓reduceIte]
      rw [hIj_sum, hfib_pair, Finset.sum_pair hr₁₂]
      have hbiU_pair : ({r₁, r₂} : Finset (Fin h)).biUnion F = F r₁ ∪ F r₂ := by ext v; simp
      have hsdiff := Finset.sum_sdiff (hDm_sub m) (f := fun v ↦ 2 ^ v)
      simp only [Dm, hfib_pair, hbiU_pair] at hsdiff ⊢
      have hunion_inter := Finset.sum_union_inter (s₁ := F r₁) (s₂ := F r₂) (f := fun v ↦ 2 ^ v)
      rw [hF_sum r₁, hF_sum r₂] at hunion_inter
      omega
    · simp only [hmm₁, ↓reduceIte, add_zero]
      rw [hIj_sum]
      obtain ⟨rm, hrm⟩ := Finset.card_eq_one.mp (hfib_other m hm hmm₁)
      have hbiU_sing : ({rm} : Finset (Fin h)).biUnion F = F rm := by simp
      have hsdiff := Finset.sum_sdiff (hDm_sub m) (f := fun v ↦ 2 ^ v)
      simp only [Dm, hrm, hbiU_sing, Finset.sum_singleton] at hsdiff ⊢
      rw [hF_sum rm] at hsdiff
      omega
  have htot_eq : (∑ r, b r) + ∑ m ∈ Finset.univ.erase i₀, ∑ v ∈ Dm m, 2 ^ v =
      (∑ m ∈ Finset.univ.erase i₀, binaryTruncSum (W m) T) + ∑ v ∈ F r₁ ∩ F r₂, 2 ^ v := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps b, ← Finset.sum_add_distrib]
    calc ∑ m ∈ Finset.univ.erase i₀, ((∑ r ∈ fib m, b r) + ∑ v ∈ Dm m, 2 ^ v)
        = ∑ m ∈ Finset.univ.erase i₀,
            (binaryTruncSum (W m) T + if m = m₁ then ∑ v ∈ F r₁ ∩ F r₂, 2 ^ v else 0) :=
          Finset.sum_congr rfl fun m hm ↦ hfiber_b m hm
      _ = (∑ m ∈ Finset.univ.erase i₀, binaryTruncSum (W m) T) +
            ∑ v ∈ F r₁ ∩ F r₂, 2 ^ v := by
          rw [Finset.sum_add_distrib]; simp [hm₁_mem]
  have hinter_sum : ∑ v ∈ F r₁ ∩ F r₂, 2 ^ v =
      a + ∑ m ∈ Finset.univ.erase i₀, ∑ v ∈ Dm m, 2 ^ v := by rw [hsum] at htot_eq; omega
  have hDm_disj : ((Finset.univ.erase i₀ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint Dm :=
    fun j₁ _ j₂ _ hjne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hdisj hjne) (hDm_W j₁ hx₁) (hDm_W j₂ hx₂)
  have hSa_disj_Dm : Disjoint Sa ((Finset.univ.erase i₀).biUnion Dm) := by
    refine Finset.disjoint_left.mpr fun x hxSa hxU ↦ ?_
    rw [Finset.mem_biUnion] at hxU
    obtain ⟨j, hj, hxj⟩ := hxU
    exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hj).1.symm) (hSaW hxSa) (hDm_W j hxj)
  let U : Finset ℕ := Sa ∪ (Finset.univ.erase i₀).biUnion Dm
  have hU_eq : F r₁ ∩ F r₂ = U := sum_two_pow_inj <| by
    rw [Finset.sum_union hSa_disj_Dm, Finset.sum_biUnion hDm_disj,
      Nat.sum_two_pow_bitSupport a, hinter_sum]
  obtain ⟨u₀, hu₀Sa⟩ := hSa_ne
  have hu₀_inter : u₀ ∈ F r₁ ∩ F r₂ := hU_eq.symm ▸ Finset.mem_union_left _ hu₀Sa
  have hu₀_Wm₁ : u₀ ∈ W m₁ := hcr₁ ▸ hF_W r₁ (Finset.mem_inter.mp hu₀_inter).1
  exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hm₁_mem).1.symm) (hSaW hu₀Sa) hu₀_Wm₁

/-- **Binary complement summand rigidity.**
Let `W : Fin h → Set ℕ` be pairwise disjoint, `a ∈ (W i₀).binaryPowerBasis` with
`a < 2 ^ (T + 1)`, and `b : Fin h → ℕ` be summands in `⋃ i, (W i).binaryPowerBasis` hitting
`(W m).binaryPowerBasis` for every `m ≠ i₀`. If
`∑ r, b r = a + ∑ j ∈ Finset.univ.erase i₀, binaryTruncSum (W j) T`, then `b r₀ = a` for some
`r₀ : Fin h`. -/
theorem exists_eq_of_sum_eq_add_binaryTruncSum_compl {h : ℕ} {W : Fin h → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) {i₀ : Fin h} {a T : ℕ}
    (ha : a ∈ (W i₀).binaryPowerBasis) (haT : a < 2 ^ (T + 1)) {b : Fin h → ℕ}
    (hb : ∀ r, b r ∈ ⋃ i, (W i).binaryPowerBasis)
    (hsurj : ∀ m : Fin h, m ≠ i₀ → ∃ r, b r ∈ (W m).binaryPowerBasis)
    (hsum : ∑ r, b r = a + ∑ j ∈ Finset.univ.erase i₀, binaryTruncSum (W j) T) :
    ∃ r₀, b r₀ = a := by
  classical
  let Sa : Finset ℕ := a.bitSupport
  obtain ⟨ha_ne, hSaW⟩ := Set.mem_binaryPowerBasis_iff.mp ha
  have hSaT : (Sa : Set ℕ) ⊆ Set.Iic T := fun u hu ↦ by
    have hu_rng : u ∈ Finset.range (T + 1) :=
      Nat.lt_two_pow_iff_bitSupport_subset_range.mp haT hu
    exact Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu_rng))
  have hSa_ne : Sa.Nonempty := Nat.bitSupport_nonempty_iff.mpr ha_ne
  let Ij : Fin h → Finset ℕ := fun j ↦ (Finset.Iic T).filter (· ∈ W j)
  have hIj_sum : ∀ j : Fin h, binaryTruncSum (W j) T = ∑ v ∈ Ij j, 2 ^ v :=
    fun j ↦ binaryTruncSum_eq_sum_filter (W j) T
  have hIj_W : ∀ j : Fin h, (Ij j : Set ℕ) ⊆ W j := fun j _ hx ↦ (Finset.mem_filter.mp hx).2
  have hIj_disj : ((Finset.univ.erase i₀ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint Ij :=
    fun j₁ _ j₂ _ hjne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hdisj hjne) (hIj_W j₁ hx₁) (hIj_W j₂ hx₂)
  have hSa_disj_Ij : Disjoint Sa ((Finset.univ.erase i₀).biUnion Ij) := by
    refine Finset.disjoint_left.mpr fun x hxSa hxU ↦ ?_
    rw [Finset.mem_biUnion] at hxU
    obtain ⟨j, hj, hxj⟩ := hxU
    exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hj).1.symm) (hSaW hxSa) (hIj_W j hxj)
  let S : Finset ℕ := Sa ∪ (Finset.univ.erase i₀).biUnion Ij
  have hS_sum : ∑ u ∈ S, 2 ^ u = ∑ r, b r := by
    rw [Finset.sum_union hSa_disj_Ij, Finset.sum_biUnion hIj_disj, Nat.sum_two_pow_bitSupport a,
      hsum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (hIj_sum j).symm
  have htot_lt : ∑ r, b r < 2 ^ (T + 1) := by
    rw [← hS_sum]
    refine Nat.sum_two_pow_lt_two_pow fun u hu ↦ Nat.lt_succ_of_le ?_
    rcases Finset.mem_union.mp hu with huSa | huU
    · exact Set.mem_Iic.mp (hSaT huSa)
    · rw [Finset.mem_biUnion] at huU
      obtain ⟨j, -, hxj⟩ := huU
      exact Finset.mem_Iic.mp (Finset.mem_filter.mp hxj).1
  choose c hc using fun r : Fin h ↦ Set.mem_iUnion.mp (hb r)
  have hc_unique : ∀ (r m : Fin h), b r ∈ (W m).binaryPowerBasis → c r = m := by
    intro r m hbm
    by_contra hne
    exact Set.disjoint_left.mp (Set.disjoint_binaryPowerBasis (hdisj hne)) (hc r) hbm
  let F : Fin h → Finset ℕ := fun r ↦ (b r).bitSupport
  have hF_W : ∀ r : Fin h, (F r : Set ℕ) ⊆ W (c r) :=
    fun r ↦ (Set.mem_binaryPowerBasis_iff.mp (hc r)).2
  have hF_sum : ∀ r : Fin h, ∑ u ∈ F r, 2 ^ u = b r := fun r ↦ Nat.sum_two_pow_bitSupport (b r)
  have hF_T : ∀ r : Fin h, (F r : Set ℕ) ⊆ Set.Iic T := by
    intro r u hu
    have hbr_le : b r ≤ ∑ s, b s :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hrng := Nat.lt_two_pow_iff_bitSupport_subset_range.mp (lt_of_le_of_lt hbr_le htot_lt) hu
    exact Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hrng))
  have herase_sub_img : Finset.univ.erase i₀ ⊆ Finset.univ.image c := by
    intro m hm
    obtain ⟨r, hrm⟩ := hsurj m (Finset.mem_erase.mp hm).1
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hc_unique r m hrm⟩
  by_cases hi₀ : i₀ ∈ Finset.univ.image c
  · have himg_univ : Finset.univ.image c = Finset.univ := by
      ext m
      simp only [Finset.mem_univ, iff_true]
      by_cases hm : m = i₀
      · exact hm ▸ hi₀
      · exact herase_sub_img (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
    have hcinj : Function.Injective c := by
      have hinjOn := Finset.injOn_of_card_image_eq (by rw [himg_univ] :
        (Finset.univ.image c).card = (Finset.univ : Finset (Fin h)).card)
      exact fun r₁ r₂ heq ↦ hinjOn (Finset.mem_univ r₁) (Finset.mem_univ r₂) heq
    obtain ⟨r₀, -, hr₀⟩ := Finset.mem_image.mp hi₀
    have hF_disj : ((Finset.univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint F :=
      fun r₁ _ r₂ _ hrne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
        Set.disjoint_left.mp (hdisj (hcinj.ne hrne)) (hF_W r₁ hu₁) (hF_W r₂ hu₂)
    have hbiU_eq : Finset.univ.biUnion F = S := sum_two_pow_inj <| by
      rw [Finset.sum_biUnion hF_disj, hS_sum]
      exact Finset.sum_congr rfl fun r _ ↦ hF_sum r
    have hFr₀_eq : F r₀ = Sa := by
      ext u
      constructor
      · intro hu
        have huS : u ∈ S := hbiU_eq ▸ Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_univ r₀, hu⟩
        rcases Finset.mem_union.mp huS with huSa | huU
        · exact huSa
        · exfalso
          rw [Finset.mem_biUnion] at huU
          obtain ⟨j, hj, hxj⟩ := huU
          exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hj).1.symm)
            (hr₀ ▸ hF_W r₀ hu) (hIj_W j hxj)
      · intro huSa
        have huF : u ∈ Finset.univ.biUnion F :=
          hbiU_eq.symm ▸ Finset.mem_union_left _ huSa
        rw [Finset.mem_biUnion] at huF
        obtain ⟨r, -, hur⟩ := huF
        have hcr : c r = i₀ := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) (hF_W r hur) (hSaW huSa)
        exact hcinj (hcr.trans hr₀.symm) ▸ hur
    refine ⟨r₀, ?_⟩
    rw [← hF_sum r₀, hFr₀_eq]
    exact Nat.sum_two_pow_bitSupport a
  · exact (not_notMem_image_of_sum_eq_add_binaryTruncSum_compl hdisj hSa_ne hSaW hF_W hF_T
      herase_sub_img hsum hi₀).elim

end Papers.arxiv_2301_11148
