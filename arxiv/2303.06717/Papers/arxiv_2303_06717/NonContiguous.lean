module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06717.HigherDim

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tilings for Non-Contiguous Sets

Formalizes Section 6 ("Tilings for Non-Contiguous $C$") of Jesse Stern,
*On the Number of Distinct Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed
Size* (`arXiv:2303.06717`):

- `intervalMaxTilingsConjecture`: open conjecture asserting
  $|\mathcal{T}(\alpha, C)| \le |\mathcal{T}(\alpha, [n])|$ for every finite $C \subset
  \mathbb{Z}^d$ with $|C| = n$.
- `cor_minRift`: every nonempty rift of $(A, B) \in \mathcal{T}(\alpha, [n])$
  has cardinality at least $k_r = |r_1|$.
- `cor_initialOrNone`: unique meta-point index subset $M \subseteq
  \{0, \dots, n/(k_s + k_r) - 1\}$ characterizing $A$ for $(A, B) \in \mathcal{T}(\alpha, [n])$.
- `lemma_tileTilings`: $|\mathcal{T}(\alpha', A)| \le$
  $|\mathcal{T}(\alpha', [\alpha])|$ for any $(A, B) \in \mathcal{T}(\alpha, [n])$.
- `cor_dTileTiling` and `card_tilings_tile_le_box`: $d$-dimensional
  extensions for $(A, B) \in \mathcal{T}((\alpha_1, \dots, \alpha_d), [n_1] \times \cdots \times
  [n_d])$.
-/

public section

open scoped Pointwise BigOperators

namespace Papers.arxiv_2303_06717

/-! ### 1. Open Conjecture -/

/-- Conjecture (, Stern 2023): for all $\alpha, n, d \in \mathbb{Z}^+$ and
every finite $C \subset \mathbb{Z}^d$ with $|C| = n$,
$|\mathcal{T}(\alpha, C)| \le |\mathcal{T}(\alpha, [n])|$. -/
def intervalMaxTilingsConjecture : Prop :=
  ∀ (α n d : ℕ), 0 < α → 0 < n → 0 < d →
    ∀ (C : Finset (Fin d → ℤ)), C.card = n →
      (tilings α C).card ≤ (tilings α (interval n)).card

lemma intervalMaxTilingsConjecture_def :
    intervalMaxTilingsConjecture =
      ∀ (α n d : ℕ), 0 < α → 0 < n → 0 < d →
        ∀ (C : Finset (Fin d → ℤ)), C.card = n →
          (tilings α C).card ≤ (tilings α (interval n)).card := by
  unfold intervalMaxTilingsConjecture; rfl

/-! ### 2. Structural Corollaries -/

/-- Corollary: for any $(A, B) \in \mathcal{T}(\alpha, [n])$ and any nonempty
rift $r_i$ of $A$ in $[n]$, $|r_1| \le |r_i|$. -/
theorem cor_minRift {α n i : ℕ} (hα : 0 < α) (hn : 0 < n) {A B : Finset ℤ}
    (hp : (A, B) ∈ tilings α (interval n)) (hne : (rift A n i).Nonempty) :
    firstRiftSize A n ≤ (rift A n i).card := by
  rcases Nat.eq_zero_or_pos (firstRiftSize A n) with h0 | hkr_pos
  · exact h0 ▸ Nat.zero_le _
  · obtain ⟨hT, _, hAcard⟩ := (mem_tilings hα).mp hp
    have hsub : A ⊆ interval n := subset_of_mem_tilings hp
    have h1 : (1 : ℤ) ∈ A := one_mem_fst_of_mem_tilings_interval hp
    have h1_I : (1 : ℤ) ∈ interval n := one_mem_interval hn
    have hks_pos : 0 < firstSegSize A n := firstSegSize_pos h1
    set ks := firstSegSize A n
    set kr := firstRiftSize A n
    set d := ks + kr
    have hd_pos : 0 < d := by omega
    obtain ⟨_, hd_dvd_n, hblocks⟩ := block_structure_of_mem_tilings hp hkr_pos
    obtain ⟨lo, hi, hle, hrift, hlo1A, hhi1A⟩ := rift_is_maximal_Icc hsub h1 hne
    have hhi_gap : hi ∈ interval n \ A := rift_subset A n i (hrift ▸ Finset.right_mem_Icc.mpr hle)
    obtain ⟨hhiI, hhiA⟩ := Finset.mem_sdiff.mp hhi_gap
    have hhi1 : 1 ≤ hi := (mem_interval.mp h1_I).1.trans (mem_interval.mp hhiI).1
    have hhi1_n : hi + 1 ≤ n := (mem_interval.mp (hsub hhi1A)).2
    have hhi_lt_n : hi.toNat < n := by omega
    set t := hi.toNat / d
    have ht_mul_le : t * d ≤ hi.toNat := Nat.div_mul_le_self hi.toNat d
    have ht_lt_n : t * d < n := lt_of_le_of_lt ht_mul_le hhi_lt_n
    have hhi_lt_mul : hi.toNat < (t + 1) * d := by
      have hdiv := Nat.div_add_mod hi.toNat d
      have hmod := Nat.mod_lt hi.toNat hd_pos
      rw [Nat.mul_comm d t] at hdiv
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hhi_z_ge : (t : ℤ) * (d : ℤ) ≤ hi := by
      have hcast : ((t * d : ℕ) : ℤ) ≤ (hi.toNat : ℤ) := by exact_mod_cast ht_mul_le
      rwa [Nat.cast_mul, Int.toNat_of_nonneg (by omega)] at hcast
    have hhi_z_lt : hi < ((t : ℤ) + 1) * (d : ℤ) := by
      have hcast : (hi.toNat : ℤ) < (((t + 1) * d : ℕ) : ℤ) := by exact_mod_cast hhi_lt_mul
      rw [Int.toNat_of_nonneg (by omega), Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    have hA_filt_ne : (A.filter (fun a ↦ (t : ℤ) * (d : ℤ) + 1 ≤ a ∧
        a ≤ ((t : ℤ) + 1) * (d : ℤ))).Nonempty :=
      ⟨hi + 1, Finset.mem_filter.mpr ⟨hhi1A, by linarith, by linarith⟩⟩
    have hblock_t := (hblocks t ht_lt_n).2.1
    have hA_filt_eq : A.filter (fun a ↦ (t : ℤ) * (d : ℤ) + 1 ≤ a ∧
        a ≤ ((t : ℤ) + 1) * (d : ℤ)) =
        Finset.Icc ((t : ℤ) * (d : ℤ) + 1) ((t : ℤ) * (d : ℤ) + (ks : ℤ)) := by
      rcases hblock_t with hemp | hIcc
      · rw [hemp] at hA_filt_ne; exact absurd hA_filt_ne Finset.not_nonempty_empty
      · exact hIcc
    have hhi1_mem_Icc : hi + 1 ∈ Finset.Icc ((t : ℤ) * (d : ℤ) + 1)
        ((t : ℤ) * (d : ℤ) + (ks : ℤ)) := by
      rw [← hA_filt_eq, Finset.mem_filter]
      exact ⟨hhi1A, by linarith, by linarith⟩
    have hhi1_le_ks := (Finset.mem_Icc.mp hhi1_mem_Icc).2
    have hhi_eq : hi = (t : ℤ) * (d : ℤ) := by
      by_contra hne_hi
      have hhi_ge : (t : ℤ) * (d : ℤ) + 1 ≤ hi := by omega
      have hhi_mem_Icc : hi ∈ Finset.Icc ((t : ℤ) * (d : ℤ) + 1)
          ((t : ℤ) * (d : ℤ) + (ks : ℤ)) :=
        Finset.mem_Icc.mpr ⟨hhi_ge, by omega⟩
      rw [← hA_filt_eq, Finset.mem_filter] at hhi_mem_Icc
      exact hhiA hhi_mem_Icc.1
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with ht0 | hpos
      · exfalso
        rw [ht0, Nat.cast_zero, zero_mul] at hhi_eq
        linarith
      · exact hpos
    have ht1_lt_n : (t - 1) * d < n := by
      have hlt : (t - 1) * d < t * d := Nat.mul_lt_mul_of_pos_right (by omega) hd_pos
      exact lt_trans hlt ht_lt_n
    have hblock_prev := (hblocks (t - 1) ht1_lt_n).2.1
    have htd_cast : ((t - 1 : ℕ) : ℤ) * (d : ℤ) + (d : ℤ) = hi := by
      have ht1_z : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      rw [hhi_eq, ht1_z]
      ring
    have hd_cast : (d : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
    have hgap_notA : ∀ z ∈ Finset.Icc (hi - (kr : ℤ) + 1) hi, z ∉ A := by
      intro z hz hzA
      obtain ⟨hz_lo, hz_hi⟩ := Finset.mem_Icc.mp hz
      have hz_filt : z ∈ A.filter (fun a ↦ ((t - 1 : ℕ) : ℤ) * (d : ℤ) + 1 ≤ a ∧
          a ≤ (((t - 1 : ℕ) : ℤ) + 1) * (d : ℤ)) :=
        Finset.mem_filter.mpr ⟨hzA, by linarith, by linarith⟩
      rcases hblock_prev with hemp | hIcc
      · rw [hemp] at hz_filt; exact Finset.notMem_empty z hz_filt
      · rw [hIcc, Finset.mem_Icc] at hz_filt
        linarith [hz_filt.2]
    have hlo_le : lo ≤ hi - (kr : ℤ) + 1 := by
      by_contra hgt
      push Not at hgt
      exact hgap_notA (lo - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hlo1A
    have hsub_rift : Finset.Icc (hi - (kr : ℤ) + 1) hi ⊆ rift A n i := by
      rw [hrift]
      exact Finset.Icc_subset_Icc hlo_le le_rfl
    have hcard := Finset.card_le_card hsub_rift
    rw [Int.card_Icc] at hcard
    omega

private lemma mem_interval_add_singleton {ks : ℕ} {m d : ℤ} {x : ℤ} :
    x ∈ interval ks + {m * d} ↔ m * d + 1 ≤ x ∧ x ≤ m * d + (ks : ℤ) := by
  simp only [Finset.mem_add, Finset.mem_singleton, mem_interval]
  constructor
  · rintro ⟨a, ⟨ha1, haks⟩, _, rfl, rfl⟩; omega
  · rintro ⟨hxlo, hxhi⟩; exact ⟨x - m * d, ⟨by omega, by omega⟩, m * d, rfl, by omega⟩

/-- Corollary: for every $(A, B) \in \mathcal{T}(\alpha, [n])$, there
exists a unique subset $M \subseteq \{0, \dots, n / (k_s + k_r) - 1\}$ such that
$A = \bigcup_{m \in M} ([1, k_s] + \{m (k_s + k_r)\})$. -/
theorem cor_initialOrNone {α n : ℕ} (hα : 0 < α) (hn : 0 < n) {A B : Finset ℤ}
    (hp : (A, B) ∈ tilings α (interval n)) :
    let ks := firstSegSize A n
    let kr := firstRiftSize A n
    ∃! M : Finset ℕ, M ⊆ Finset.range (n / (ks + kr)) ∧
      A = M.biUnion fun m ↦
        interval ks + {(m : ℤ) * ((ks + kr : ℕ) : ℤ)} := by
  obtain ⟨_, hT, _, hAcard, hsub, h1, hks_pos⟩ := mem_tilings_interval_props hp
  set ks := firstSegSize A n
  set kr := firstRiftSize A n
  have hd_pos : 0 < ks + kr := by omega
  have huniq : ∀ {M₁ M₂ : Finset ℕ},
      A = M₁.biUnion (fun m ↦ interval ks + {(m : ℤ) * ((ks + kr : ℕ) : ℤ)}) →
      A = M₂.biUnion (fun m ↦ interval ks + {(m : ℤ) * ((ks + kr : ℕ) : ℤ)}) →
      M₁ = M₂ := by
    intro M₁ M₂ hM₁ hM₂
    have hsub_fun : ∀ {S T : Finset ℕ},
        A = S.biUnion (fun m ↦ interval ks + {(m : ℤ) * ((ks + kr : ℕ) : ℤ)}) →
        A = T.biUnion (fun m ↦ interval ks + {(m : ℤ) * ((ks + kr : ℕ) : ℤ)}) →
        S ⊆ T := by
      intro S T hS hT_eq m hm
      have hxA : (m : ℤ) * ((ks + kr : ℕ) : ℤ) + 1 ∈ A := by
        rw [hS, Finset.mem_biUnion]
        exact ⟨m, hm, mem_interval_add_singleton.mpr ⟨le_rfl, by omega⟩⟩
      rw [hT_eq, Finset.mem_biUnion] at hxA
      obtain ⟨m', hm', hmem'⟩ := hxA
      obtain ⟨hlo, hhi⟩ := mem_interval_add_singleton.mp hmem'
      have hlt_left : (m' : ℤ) * ((ks + kr : ℕ) : ℤ) ≤ (m : ℤ) * ((ks + kr : ℕ) : ℤ) := by omega
      have hlt_right : (m : ℤ) * ((ks + kr : ℕ) : ℤ) < ((m' : ℤ) + 1) * ((ks + kr : ℕ) : ℤ) := by
        have hd_cast : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
        nlinarith
      have hle_m : m' ≤ m := by
        have h1' : m' * (ks + kr) ≤ m * (ks + kr) := by exact_mod_cast hlt_left
        exact Nat.le_of_mul_le_mul_right h1' hd_pos
      have hlt_m : m < m' + 1 := by
        have hlt_z : (m : ℤ) * ((ks + kr : ℕ) : ℤ) <
            ((m' + 1 : ℕ) : ℤ) * ((ks + kr : ℕ) : ℤ) := by
          push_cast; exact hlt_right
        have h1' : m * (ks + kr) < (m' + 1) * (ks + kr) := by exact_mod_cast hlt_z
        exact Nat.lt_of_mul_lt_mul_right h1'
      have heq_m : m = m' := by omega
      rwa [heq_m]
    exact Finset.Subset.antisymm (hsub_fun hM₁ hM₂) (hsub_fun hM₂ hM₁)
  rcases Nat.eq_zero_or_pos kr with hkr0 | hkr_pos
  · have hks_card : ks = A.card := (firstRiftSize_eq_zero_iff hsub h1).mp hkr0
    have hks_α : ks = α := hks_card.trans hAcard
    have hfs_eq : firstSegment A n = A := by
      apply Finset.eq_of_subset_of_card_le (firstSegment_subset A n)
      have hle : A.card ≤ (firstSegment A n).card := by
        rw [← firstSegSize_def]
        exact hks_card.ge
      exact hle
    have hA_eq : A = interval ks := by
      rw [← hfs_eq, firstSegment_eq_interval hsub h1]
    have hdvd_αn : α ∣ n := by
      have hc := hT.card_dvd
      rwa [hAcard, card_interval] at hc
    have hdiv_pos : 0 < n / (ks + kr) := by
      rw [hkr0, add_zero, hks_α]
      exact Nat.div_pos (Nat.le_of_dvd hn hdvd_αn) hα
    have h0_eq : A = ({0} : Finset ℕ).biUnion fun m ↦
        interval ks + {(m : ℤ) * ((ks + kr : ℕ) : ℤ)} := by
      rw [hA_eq, Finset.singleton_biUnion]
      simp only [Nat.cast_zero, zero_mul]
      ext x
      simp [Finset.mem_add]
    refine ⟨{0}, ⟨?_, h0_eq⟩, fun M' ⟨_, hM'⟩ ↦ huniq hM' h0_eq⟩
    intro m hm
    rw [Finset.mem_singleton.mp hm, Finset.mem_range]
    exact hdiv_pos
  · have hp_sr : (A, B) ∈ tilingsWithSegRift α n ks kr := mem_tilingsWithSegRift.mpr ⟨hp, rfl, rfl⟩
    obtain ⟨_, _, hd_dvd_n, hcomp_mem, _, hexp_eq⟩ := compressTiling_spec hkr_pos hp_sr
    have hA₀_sub : (compressTiling ks kr (A, B)).1 ⊆ interval (n / (ks + kr)) :=
      subset_of_mem_tilings hcomp_mem
    have hExpA : expandA ks kr (compressA ks kr A) = A := by
      have h1' := congrArg Prod.fst hexp_eq
      rwa [compressTiling_def, expandTiling_def] at h1'
    set M := (compressA ks kr A).image fun m : ℤ ↦ (m - 1).toNat
    have hM_sub : M ⊆ Finset.range (n / (ks + kr)) := by
      intro m hm
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hm
      have hx₀' : x₀ ∈ (compressTiling ks kr (A, B)).1 := by rwa [compressTiling_def]
      have hx₀I := mem_interval.mp (hA₀_sub hx₀')
      rw [Finset.mem_range]
      omega
    have hM_eq : A = M.biUnion fun m ↦ interval ks + {(m : ℤ) * ((ks + kr : ℕ) : ℤ)} := by
      conv_lhs => rw [← hExpA, expandA_def]
      ext z
      rw [Finset.mem_biUnion, Finset.mem_biUnion]
      constructor
      · rintro ⟨x₀, hx₀, hzIcc⟩
        obtain ⟨hzlo, hzhi⟩ := Finset.mem_Icc.mp hzIcc
        have hx₀' : x₀ ∈ (compressTiling ks kr (A, B)).1 := by rwa [compressTiling_def]
        have hx₀I := mem_interval.mp (hA₀_sub hx₀')
        refine ⟨(x₀ - 1).toNat, Finset.mem_image_of_mem _ hx₀, mem_interval_add_singleton.mpr ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]
        exact ⟨hzlo, hzhi⟩
      · rintro ⟨m, hmM, hzm⟩
        obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hmM
        have hx₀' : x₀ ∈ (compressTiling ks kr (A, B)).1 := by rwa [compressTiling_def]
        have hx₀I := mem_interval.mp (hA₀_sub hx₀')
        obtain ⟨hzlo, hzhi⟩ := mem_interval_add_singleton.mp hzm
        rw [Int.toNat_of_nonneg (by omega)] at hzlo hzhi
        exact ⟨x₀, hx₀, Finset.mem_Icc.mpr ⟨hzlo, hzhi⟩⟩
    exact ⟨M, ⟨hM_sub, hM_eq⟩, fun M' ⟨_, hM'⟩ ↦ huniq hM' hM_eq⟩

/-! ### 3. Zero-Carry One-Step Compression -/

private lemma ediv_emod_of_eq {x q r m : ℤ} (hm : 0 < m) (hr0 : 0 ≤ r) (hrm : r < m)
    (heq : x = q * m + r) : x / m = q ∧ x % m = r := by
  have hdiv := Int.mul_ediv_add_emod x m
  have hr0' := Int.emod_nonneg x (ne_of_gt hm)
  have hrm' := Int.emod_lt_of_pos x hm
  have hq : x / m = q := by
    rcases lt_trichotomy (x / m) q with hlt | hq | hgt
    · have : m * (x / m) ≤ m * (q - 1) := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hm)
      nlinarith
    · exact hq
    · have : m * (q + 1) ≤ m * (x / m) := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hm)
      nlinarith
  exact ⟨hq, by rw [hq] at hdiv; linarith⟩

private lemma eq_of_image_eq_of_injOn {α β : Type*} [DecidableEq β]
    {g : α → β} {U : Set α} (hg : Set.InjOn g U) {S₁ S₂ : Finset α}
    (h₁ : (S₁ : Set α) ⊆ U) (h₂ : (S₂ : Set α) ⊆ U) (heq : S₁.image g = S₂.image g) :
    S₁ = S₂ := by
  have hsub : ∀ {A B : Finset α}, (A : Set α) ⊆ U → (B : Set α) ⊆ U →
      A.image g = B.image g → A ⊆ B := fun hA hB hAB a ha ↦ by
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (hAB ▸ Finset.mem_image_of_mem g ha)
    rwa [← hg (hB hb) (hA ha) hba]
  exact Finset.Subset.antisymm (hsub h₁ h₂ heq) (hsub h₂ h₁ heq.symm)

private def stepCompressShift (ks kr : ℕ) (y : ℤ) : ℤ :=
  (y / ((ks + kr : ℕ) : ℤ)) * (ks : ℤ) + (y % ((ks + kr : ℕ) : ℤ))

private def stepCompressPt (ks kr : ℕ) (x : ℤ) : ℤ :=
  stepCompressShift ks kr (x - 1) + 1

private lemma stepCompressShift_zero (ks kr : ℕ) : stepCompressShift ks kr 0 = 0 := by
  simp [stepCompressShift]

private lemma stepCompressShift_nonneg {ks kr : ℕ} (y : ℤ) (hy : 0 ≤ y) :
    0 ≤ stepCompressShift ks kr y := by
  rcases Nat.eq_zero_or_pos (ks + kr) with hd0 | hd_pos
  · have hks0 : ks = 0 := by omega
    have hkr0 : kr = 0 := by omega
    simpa [stepCompressShift, hks0, hkr0] using hy
  · have hq := Int.ediv_nonneg hy (by positivity : (0 : ℤ) ≤ ((ks + kr : ℕ) : ℤ))
    have hr := Int.emod_nonneg y (by positivity : ((ks + kr : ℕ) : ℤ) ≠ 0)
    have hmul : 0 ≤ (y / ((ks + kr : ℕ) : ℤ)) * (ks : ℤ) := mul_nonneg hq (Nat.cast_nonneg ks)
    unfold stepCompressShift
    linarith

private lemma stepCompressShift_injOn {ks kr : ℕ} (hks : 0 < ks) (hkr : 0 < kr) :
    Set.InjOn (stepCompressShift ks kr) {y : ℤ | y % ((ks + kr : ℕ) : ℤ) < (ks : ℤ)} := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hd_pos : (0 : ℤ) < ((ks + kr : ℕ) : ℤ) := by positivity
  have hks_pos : (0 : ℤ) < (ks : ℤ) := Nat.cast_pos.mpr hks
  have hr1_0 := Int.emod_nonneg y₁ (ne_of_gt hd_pos)
  have hr2_0 := Int.emod_nonneg y₂ (ne_of_gt hd_pos)
  have h1 := ediv_emod_of_eq hks_pos hr1_0 hy₁ (rfl : stepCompressShift ks kr y₁ = _)
  have h2 := ediv_emod_of_eq hks_pos hr2_0 hy₂ (rfl : stepCompressShift ks kr y₂ = _)
  rw [heq] at h1
  have hdiv1 := Int.mul_ediv_add_emod y₁ ((ks + kr : ℕ) : ℤ)
  have hdiv2 := Int.mul_ediv_add_emod y₂ ((ks + kr : ℕ) : ℤ)
  have hq : y₁ / ((ks + kr : ℕ) : ℤ) = y₂ / ((ks + kr : ℕ) : ℤ) := h1.1.symm.trans h2.1
  have hr : y₁ % ((ks + kr : ℕ) : ℤ) = y₂ % ((ks + kr : ℕ) : ℤ) := h1.2.symm.trans h2.2
  rw [← hdiv1, ← hdiv2, hq, hr]

private lemma stepCompressPt_injOn {ks kr : ℕ} (hks : 0 < ks) (hkr : 0 < kr) :
    Set.InjOn (stepCompressPt ks kr) {x : ℤ | (x - 1) % ((ks + kr : ℕ) : ℤ) < (ks : ℤ)} := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hsh : stepCompressShift ks kr (x₁ - 1) = stepCompressShift ks kr (x₂ - 1) := by
    unfold stepCompressPt at heq; omega
  have hsub := stepCompressShift_injOn hks hkr hx₁ hx₂ hsh
  omega

private lemma stepCompressPt_add {ks kr : ℕ} (hks : 0 < ks) (hkr : 0 < kr) (hdvd : ks ∣ kr)
    {a b : ℤ} (ha : (a - 1) % ((ks + kr : ℕ) : ℤ) < (ks : ℤ))
    (hb : b % ((ks + kr : ℕ) : ℤ) < (ks : ℤ)) :
    stepCompressPt ks kr (a + b) = stepCompressPt ks kr a + stepCompressShift ks kr b := by
  have hks_le_kr : ks ≤ kr := Nat.le_of_dvd hkr hdvd
  have h2ks_le : (2 : ℤ) * (ks : ℤ) ≤ ((ks + kr : ℕ) : ℤ) := by
    have : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
    have : (ks : ℤ) ≤ (kr : ℤ) := by exact_mod_cast hks_le_kr
    linarith
  have hd_pos : (0 : ℤ) < ((ks + kr : ℕ) : ℤ) := by positivity
  set d := ((ks + kr : ℕ) : ℤ)
  have hra0 := Int.emod_nonneg (a - 1) (ne_of_gt hd_pos)
  have hrb0 := Int.emod_nonneg b (ne_of_gt hd_pos)
  have hdiv_a := Int.mul_ediv_add_emod (a - 1) d
  have hdiv_b := Int.mul_ediv_add_emod b d
  have hsum : a + b - 1 = ((a - 1) / d + b / d) * d + ((a - 1) % d + b % d) := by
    nlinarith
  have hpair := ediv_emod_of_eq hd_pos (by linarith) (by linarith) hsum
  change stepCompressShift ks kr (a + b - 1) + 1 =
    stepCompressShift ks kr (a - 1) + 1 + stepCompressShift ks kr b
  unfold stepCompressShift
  rw [hpair.1, hpair.2]
  ring

private lemma stepCompress_of_mem_tilings {α n : ℕ} (hα : 0 < α) (hn : 0 < n)
    {A B : Finset ℤ} (hp : (A, B) ∈ tilings α (interval n))
    (hkr : 0 < firstRiftSize A n) :
    let ks := firstSegSize A n
    let kr := firstRiftSize A n
    let n' := ks * (n / (ks + kr))
    let A' := (scaleA ks (compressTiling ks kr (A, B))).1
    let B' := (scaleA ks (compressTiling ks kr (A, B))).2
    n' < n ∧ (A', B') ∈ tilings α (interval n') ∧
      ks ∣ kr ∧
      (∀ a ∈ A, (a - 1) % ((ks + kr : ℕ) : ℤ) < (ks : ℤ)) ∧
      A.image (stepCompressPt ks kr) = A' := by
  obtain ⟨_, _, _, _, hsub, h1, hks_pos⟩ := mem_tilings_interval_props hp
  set ks := firstSegSize A n
  set kr := firstRiftSize A n
  have hp_sr : (A, B) ∈ tilingsWithSegRift α n ks kr := mem_tilingsWithSegRift.mpr ⟨hp, rfl, rfl⟩
  obtain ⟨hks_dvd_α, hks_dvd_kr, hd_dvd_n, hcomp_mem, _, hexp_eq⟩ :=
    compressTiling_spec hkr hp_sr
  have hα₀_pos : 0 < α / ks := Nat.div_pos (Nat.le_of_dvd hα hks_dvd_α) hks_pos
  have hdiv_pos : 0 < n / (ks + kr) := Nat.div_pos (Nat.le_of_dvd hn hd_dvd_n) (by omega)
  have hn'_lt : ks * (n / (ks + kr)) < n := by
    have hmul : (ks + kr) * (n / (ks + kr)) = n := by
      rw [mul_comm]; exact Nat.div_mul_cancel hd_dvd_n
    have hlt : ks * (n / (ks + kr)) < (ks + kr) * (n / (ks + kr)) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hdiv_pos
    omega
  have hsc_mem :
      scaleA ks (compressTiling ks kr (A, B)) ∈ tilings α (interval (ks * (n / (ks + kr)))) := by
    have hsc := scaleA_mem_tilings hks_pos hα₀_pos hcomp_mem
    rwa [Nat.mul_div_cancel' hks_dvd_α] at hsc
  have hExpA : expandA ks kr (compressA ks kr A) = A := by
    have h1' := congrArg Prod.fst hexp_eq
    rwa [compressTiling_def, expandTiling_def] at h1'
  have hd_cast : ((ks + kr : ℕ) : ℤ) = (ks : ℤ) + (kr : ℤ) := Nat.cast_add ks kr
  have hd_pos : (0 : ℤ) < ((ks + kr : ℕ) : ℤ) := by positivity
  have hmod_A : ∀ a ∈ A, (a - 1) % ((ks + kr : ℕ) : ℤ) < (ks : ℤ) := by
    intro a haA
    rw [← hExpA, expandA_def, Finset.mem_biUnion] at haA
    obtain ⟨m, _, haIcc⟩ := haA
    obtain ⟨halo, hahi⟩ := Finset.mem_Icc.mp haIcc
    set r : ℤ := a - 1 - (m - 1) * ((ks + kr : ℕ) : ℤ)
    have hr_lt : r < ((ks + kr : ℕ) : ℤ) := by dsimp only [r]; linarith
    have heq_a : a - 1 = (m - 1) * ((ks + kr : ℕ) : ℤ) + r := by dsimp only [r]; ring
    have hdiv := ediv_emod_of_eq hd_pos (by dsimp only [r]; linarith) hr_lt heq_a
    rw [hdiv.2]
    dsimp only [r]
    linarith
  have himg_A : A.image (stepCompressPt ks kr) = (scaleA ks (compressTiling ks kr (A, B))).1 := by
    ext z
    rw [Finset.mem_image, mem_scaleA_fst, compressTiling_def]
    constructor
    · rintro ⟨a, haA, rfl⟩
      have haA' := haA
      rw [← hExpA, expandA_def, Finset.mem_biUnion] at haA'
      obtain ⟨m, hm, haIcc⟩ := haA'
      obtain ⟨halo, hahi⟩ := Finset.mem_Icc.mp haIcc
      set r : ℤ := a - 1 - (m - 1) * ((ks + kr : ℕ) : ℤ)
      have hr_lt : r < ((ks + kr : ℕ) : ℤ) := by dsimp only [r]; linarith
      have heq_a : a - 1 = (m - 1) * ((ks + kr : ℕ) : ℤ) + r := by dsimp only [r]; ring
      have hdiv := ediv_emod_of_eq hd_pos (by dsimp only [r]; linarith) hr_lt heq_a
      refine ⟨m, hm, ?_, ?_⟩
      · unfold stepCompressPt stepCompressShift
        rw [hdiv.1, hdiv.2]
        dsimp only [r]; linarith
      · unfold stepCompressPt stepCompressShift
        rw [hdiv.1, hdiv.2]
        dsimp only [r]; linarith
    · rintro ⟨m, hm, hzlo, hzhi⟩
      set r := z - 1 - (m - 1) * (ks : ℤ)
      set a := (m - 1) * ((ks + kr : ℕ) : ℤ) + 1 + r
      have hr0 : 0 ≤ r := by linarith
      have hrks : r < (ks : ℤ) := by linarith
      have haA : a ∈ A := by
        rw [← hExpA, expandA_def, Finset.mem_biUnion]
        exact ⟨m, hm, Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
      have heq_a : a - 1 = (m - 1) * ((ks + kr : ℕ) : ℤ) + r := by dsimp only [a]; ring
      have hdiv := ediv_emod_of_eq hd_pos hr0 (by linarith : r < ((ks + kr : ℕ) : ℤ)) heq_a
      refine ⟨a, haA, ?_⟩
      unfold stepCompressPt stepCompressShift
      rw [hdiv.1, hdiv.2]
      dsimp only [r]
      ring
  exact ⟨hn'_lt, hsc_mem, hks_dvd_kr, hmod_A, himg_A⟩

/-- Lemma: for any $\alpha, \alpha', n \in \mathbb{Z}^+$ and any
$(A, B) \in \mathcal{T}(\alpha, [n])$, $|\mathcal{T}(\alpha', A)| \le
|\mathcal{T}(\alpha', [\alpha])|$. -/
theorem lemma_tileTilings {α α' n : ℕ} (hα : 0 < α) (hα' : 0 < α') (hn : 0 < n)
    {A B : Finset ℤ} (hp : (A, B) ∈ tilings α (interval n)) :
    (tilings α' A).card ≤ (tilings α' (interval α)).card := by
  induction n using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos (firstRiftSize A n) with hkr0 | hkr_pos
    · obtain ⟨_, _, _, hAcard, hsub, h1, _⟩ := mem_tilings_interval_props hp
      have hks_card := (firstRiftSize_eq_zero_iff hsub h1).mp hkr0
      have hfs_eq : firstSegment A n = A := by
        apply Finset.eq_of_subset_of_card_le (firstSegment_subset A n)
        rw [← firstSegSize_def, hks_card]
      have hA_eq : A = interval α := by
        rw [← hfs_eq, firstSegment_eq_interval hsub h1, hks_card, hAcard]
      rw [hA_eq]
    · set ks := firstSegSize A n
      set kr := firstRiftSize A n
      have h1A := one_mem_fst_of_mem_tilings_interval hp
      have hsub := subset_of_mem_tilings hp
      have hks_pos : 0 < ks := firstSegSize_pos h1A
      obtain ⟨hn'_lt, hsc_mem, hks_dvd_kr, hmod_A, himg_A⟩ :=
        stepCompress_of_mem_tilings hα hn hp hkr_pos
      set n' := ks * (n / (ks + kr))
      set A' := (scaleA ks (compressTiling ks kr (A, B))).1
      set B' := (scaleA ks (compressTiling ks kr (A, B))).2
      have hn'_pos : 0 < n' := by
        obtain ⟨_, _, _, _, hsub', h1', _⟩ := mem_tilings_interval_props hsc_mem
        have := (mem_interval.mp (hsub' h1')).2
        omega
      let φ := stepCompressPt ks kr
      let ψ := stepCompressShift ks kr
      let g : Finset ℤ × Finset ℤ → Finset ℤ × Finset ℤ := fun p ↦ (p.1.image φ, p.2.image ψ)
      let UA : Set ℤ := {x : ℤ | (x - 1) % ((ks + kr : ℕ) : ℤ) < (ks : ℤ)}
      let UB : Set ℤ := {y : ℤ | y % ((ks + kr : ℕ) : ℤ) < (ks : ℤ)}
      have hφ_inj : Set.InjOn φ UA := stepCompressPt_injOn hks_pos hkr_pos
      have hψ_inj : Set.InjOn ψ UB := stepCompressShift_injOn hks_pos hkr_pos
      have hA_sub_UA : (A : Set ℤ) ⊆ UA := fun a ha ↦ hmod_A a ha
      have hB_sub_UB : ∀ {𝒜 ℬ}, (𝒜, ℬ) ∈ tilings α' A → (ℬ : Set ℤ) ⊆ UB := by
        intro 𝒜 ℬ hAB b hb
        obtain ⟨hT', hcan', _⟩ := (mem_tilings hα').mp hAB
        have h1_mem : (1 : ℤ) ∈ 𝒜 + ℬ := hT'.add_eq.symm ▸ h1A
        obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Finset.mem_add.mp h1_mem
        have ha₁_ge : 1 ≤ a₁ := (mem_interval.mp (hsub (subset_of_mem_tilings hAB ha₁))).1
        have hb₁_ge : 0 ≤ b₁ := hcan'.nonneg hb₁
        have ha₁_eq : a₁ = 1 := by omega
        have h1_𝒜 : (1 : ℤ) ∈ 𝒜 := ha₁_eq ▸ ha₁
        have h1b_A : 1 + b ∈ A := hT'.add_mem h1_𝒜 hb
        simpa [UB, add_sub_cancel_left] using hmod_A (1 + b) h1b_A
      have hstep : (tilings α' A).card ≤ (tilings α' A').card := by
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · rintro ⟨𝒜, ℬ⟩ hAB
          have hAB' : (𝒜, ℬ) ∈ tilings α' A := Finset.mem_coe.mp hAB
          obtain ⟨hT', hcan', hcard'⟩ := (mem_tilings hα').mp hAB'
          have h𝒜_sub_A : 𝒜 ⊆ A := subset_of_mem_tilings hAB'
          have h𝒜_inj := hφ_inj.mono (Finset.coe_subset.mpr h𝒜_sub_A |>.trans hA_sub_UA)
          have hℬ_inj := hψ_inj.mono (hB_sub_UB hAB')
          have hA_inj := hφ_inj.mono hA_sub_UA
          refine Finset.mem_coe.mpr ((mem_tilings hα').mpr
            ⟨isValidTiling_iff.mpr ⟨?_, ?_⟩, isCanonical_iff.mpr ⟨?_, ?_⟩, ?_⟩)
          · have hadd : 𝒜.image φ + ℬ.image ψ = (𝒜 + ℬ).image φ := by
              ext z; simp only [Finset.mem_add, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
                exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩,
                  stepCompressPt_add hks_pos hkr_pos hks_dvd_kr (hmod_A a (h𝒜_sub_A ha))
                    (hB_sub_UB hAB' hb)⟩
              · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
                exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩,
                  (stepCompressPt_add hks_pos hkr_pos hks_dvd_kr (hmod_A a (h𝒜_sub_A ha))
                    (hB_sub_UB hAB' hb)).symm⟩
            dsimp only [g]
            rw [hadd, hT'.add_eq, himg_A]
          · dsimp only [g]
            rw [Finset.card_image_of_injOn h𝒜_inj, Finset.card_image_of_injOn hℬ_inj,
              ← hT'.card_eq, ← himg_A, Finset.card_image_of_injOn hA_inj]
          · exact Finset.mem_image.mpr ⟨0, hcan'.zero_mem, stepCompressShift_zero ks kr⟩
          · intro w hw
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
            exact stepCompressShift_nonneg b (hcan'.nonneg hb)
          · dsimp only [g]
            rw [Finset.card_image_of_injOn h𝒜_inj, hcard']
        · rintro ⟨𝒜₁, ℬ₁⟩ h₁ ⟨𝒜₂, ℬ₂⟩ h₂ heq
          have h₁' : (𝒜₁, ℬ₁) ∈ tilings α' A := Finset.mem_coe.mp h₁
          have h₂' : (𝒜₂, ℬ₂) ∈ tilings α' A := Finset.mem_coe.mp h₂
          exact Prod.ext
            (eq_of_image_eq_of_injOn hφ_inj
              (Finset.coe_subset.mpr (subset_of_mem_tilings h₁') |>.trans hA_sub_UA)
              (Finset.coe_subset.mpr (subset_of_mem_tilings h₂') |>.trans hA_sub_UA)
              (congrArg Prod.fst heq))
            (eq_of_image_eq_of_injOn hψ_inj (hB_sub_UB h₁') (hB_sub_UB h₂')
              (congrArg Prod.snd heq))
      exact le_trans hstep (ih n' hn'_lt hn'_pos hsc_mem)

/-! ### 4. Arbitrary-Dimension Tile Compression -/

private lemma card_tile_compression_aux {d : ℕ} (hd : 0 < d) {α : Fin d → ℕ}
    (hα : ∀ i, 0 < α i) {N : ℕ} :
    ∀ {n : Fin d → ℕ} {As Bs : Fin d → Finset ℤ},
      ∑ i, n i = N →
      (∀ i, 0 < n i) →
      (∀ i, (As i, Bs i) ∈ tilings (α i) (interval (n i))) →
      (∀ {α' : Fin d → ℕ}, (∀ i, 0 < α' i) →
        (projTilings α' (Fintype.piFinset As)).card ≤ (projTilings α' (box α)).card) ∧
      (∀ {α' : ℕ}, 0 < α' →
        (tilings α' (Fintype.piFinset As)).card ≤ (tilings α' (box α)).card) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro n As Bs hsum hn hpi
    by_cases hbase : ∀ i, firstRiftSize (As i) (n i) = 0
    · have hAs_eq : ∀ i, As i = interval (α i) := fun i ↦ by
        obtain ⟨_, _, _, hcard, hsub, h1, _⟩ := mem_tilings_interval_props (hpi i)
        have hks := (firstRiftSize_eq_zero_iff hsub h1).mp (hbase i)
        have hfs : firstSegment (As i) (n i) = As i := by
          apply Finset.eq_of_subset_of_card_le (firstSegment_subset (As i) (n i))
          rw [← firstSegSize_def, hks]
        rw [← hfs, firstSegment_eq_interval hsub h1, hks, hcard]
      have hpi_eq : Fintype.piFinset As = box α := by
        rw [box_def]
        exact congrArg Fintype.piFinset (funext hAs_eq)
      rw [hpi_eq]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · push Not at hbase
      obtain ⟨i₀, hi₀⟩ := hbase
      have hkr_pos : 0 < firstRiftSize (As i₀) (n i₀) := Nat.pos_of_ne_zero hi₀
      set ks := firstSegSize (As i₀) (n i₀)
      set kr := firstRiftSize (As i₀) (n i₀)
      have h1i₀ := one_mem_fst_of_mem_tilings_interval (hpi i₀)
      have hks_pos : 0 < ks := firstSegSize_pos h1i₀
      obtain ⟨hn'_lt, hsc_mem, hks_dvd_kr, hmod_i₀, himg_i₀⟩ :=
        stepCompress_of_mem_tilings (hα i₀) (hn i₀) (hpi i₀) hkr_pos
      set n'₀ := ks * (n i₀ / (ks + kr))
      set As'₀ := (scaleA ks (compressTiling ks kr (As i₀, Bs i₀))).1
      set Bs'₀ := (scaleA ks (compressTiling ks kr (As i₀, Bs i₀))).2
      have hn'₀_pos : 0 < n'₀ := by
        obtain ⟨_, _, _, _, hsub', h1', _⟩ := mem_tilings_interval_props hsc_mem
        have := (mem_interval.mp (hsub' h1')).2
        omega
      let n' : Fin d → ℕ := Function.update n i₀ n'₀
      let As' : Fin d → Finset ℤ := Function.update As i₀ As'₀
      let Bs' : Fin d → Finset ℤ := Function.update Bs i₀ Bs'₀
      have hn' : ∀ i, 0 < n' i := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simpa [n'] using hn'₀_pos
        · simp [n', hi, hn i]
      have hpi' : ∀ i, (As' i, Bs' i) ∈ tilings (α i) (interval (n' i)) := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simpa [As', Bs', n'] using hsc_mem
        · simp [As', Bs', n', hi, hpi i]
      have hsum_lt : ∑ i, n' i < N := by
        rw [← hsum]
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, by simpa [n'] using hn'_lt⟩
        by_cases hi : i = i₀
        · subst hi; simpa [n'] using le_of_lt hn'_lt
        · simp [n', hi]
      have hih := ih (∑ i, n' i) hsum_lt rfl hn' hpi'
      let φ := stepCompressPt ks kr
      let ψ := stepCompressShift ks kr
      let Φ : (Fin d → ℤ) → (Fin d → ℤ) := fun x ↦ Function.update x i₀ (φ (x i₀))
      let Ψ : (Fin d → ℤ) → (Fin d → ℤ) := fun y ↦ Function.update y i₀ (ψ (y i₀))
      let UA : Set ℤ := {x : ℤ | (x - 1) % ((ks + kr : ℕ) : ℤ) < (ks : ℤ)}
      let UB : Set ℤ := {y : ℤ | y % ((ks + kr : ℕ) : ℤ) < (ks : ℤ)}
      let UAd : Set (Fin d → ℤ) := {x : Fin d → ℤ | x i₀ ∈ UA}
      let UBd : Set (Fin d → ℤ) := {y : Fin d → ℤ | y i₀ ∈ UB}
      have hφ_inj : Set.InjOn φ UA := stepCompressPt_injOn hks_pos hkr_pos
      have hψ_inj : Set.InjOn ψ UB := stepCompressShift_injOn hks_pos hkr_pos
      have hΦ_inj : Set.InjOn Φ UAd := by
        intro x₁ hx₁ x₂ hx₂ heq
        funext j
        by_cases hj : j = i₀
        · subst hj
          have hi₀_eq : φ (x₁ j) = φ (x₂ j) := by
            have := congr_fun heq j
            simpa [Φ] using this
          exact hφ_inj hx₁ hx₂ hi₀_eq
        · have := congr_fun heq j
          simpa [Φ, hj] using this
      have hΨ_inj : Set.InjOn Ψ UBd := by
        intro y₁ hy₁ y₂ hy₂ heq
        funext j
        by_cases hj : j = i₀
        · subst hj
          have hi₀_eq : ψ (y₁ j) = ψ (y₂ j) := by
            have := congr_fun heq j
            simpa [Ψ] using this
          exact hψ_inj hy₁ hy₂ hi₀_eq
        · have := congr_fun heq j
          simpa [Ψ, hj] using this
      have hA_sub_UAd : (Fintype.piFinset As : Set (Fin d → ℤ)) ⊆ UAd := fun x hx ↦
        hmod_i₀ (x i₀) (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hx) i₀)
      have himg_pi : (Fintype.piFinset As).image Φ = Fintype.piFinset As' := by
        ext x
        rw [Finset.mem_image, Fintype.mem_piFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩ j
          rw [Fintype.mem_piFinset] at ha
          by_cases hj : j = i₀
          · subst hj
            simpa [Φ, As', ← himg_i₀] using Finset.mem_image_of_mem φ (ha j)
          · simp [Φ, As', hj, ha j]
        · intro hx
          have hxi₀ : x i₀ ∈ (As i₀).image φ := by
            have h1' : x i₀ ∈ As' i₀ := hx i₀
            have h2' : As' i₀ = (As i₀).image φ := by
              simpa [As', φ] using himg_i₀.symm
            rwa [← h2']
          obtain ⟨t, ht, hφt⟩ := Finset.mem_image.mp hxi₀
          refine ⟨Function.update x i₀ t, Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩
          · by_cases hj : j = i₀
            · subst hj; simpa using ht
            · simpa [As', hj] using hx j
          · funext j
            by_cases hj : j = i₀
            · subst hj; simp [Φ, hφt]
            · simp [Φ, hj]
      have hstep_valid : ∀ {𝒜 ℬ : Finset (Fin d → ℤ)},
          IsValidTiling 𝒜 ℬ (Fintype.piFinset As) →
          IsCanonical ℬ →
          (ℬ : Set (Fin d → ℤ)) ⊆ UBd →
          IsValidTiling (𝒜.image Φ) (ℬ.image Ψ) (Fintype.piFinset As') ∧
            IsCanonical (ℬ.image Ψ) := by
        intro 𝒜 ℬ hT' hcan' hℬ_sub
        have h𝒜_sub : 𝒜 ⊆ Fintype.piFinset As := fun a ha ↦ by
          simpa using hT'.add_mem ha hcan'.zero_mem
        have h𝒜_inj := hΦ_inj.mono (Finset.coe_subset.mpr h𝒜_sub |>.trans hA_sub_UAd)
        have hℬ_inj := hΨ_inj.mono hℬ_sub
        have hA_inj := hΦ_inj.mono hA_sub_UAd
        refine ⟨isValidTiling_iff.mpr ⟨?_, ?_⟩, isCanonical_iff.mpr ⟨?_, ?_⟩⟩
        · have hadd : 𝒜.image Φ + ℬ.image Ψ = (𝒜 + ℬ).image Φ := by
            ext z; simp only [Finset.mem_add, Finset.mem_image]
            have hΦ_add : ∀ a ∈ 𝒜, ∀ b ∈ ℬ, Φ (a + b) = Φ a + Ψ b := by
              intro a ha b hb
              funext j
              by_cases hj : j = i₀
              · subst hj
                have ha' : (a j - 1) % ((ks + kr : ℕ) : ℤ) < (ks : ℤ) :=
                  hmod_i₀ (a j) (Fintype.mem_piFinset.mp (h𝒜_sub ha) j)
                have hb' : b j % ((ks + kr : ℕ) : ℤ) < (ks : ℤ) := hℬ_sub hb
                simpa [Φ, Ψ] using stepCompressPt_add hks_pos hkr_pos hks_dvd_kr ha' hb'
              · simp [Φ, Ψ, hj]
            constructor
            · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
              exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, hΦ_add a ha b hb⟩
            · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
              exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (hΦ_add a ha b hb).symm⟩
          rw [hadd, hT'.add_eq, himg_pi]
        · rw [Finset.card_image_of_injOn h𝒜_inj, Finset.card_image_of_injOn hℬ_inj,
            ← hT'.card_eq, ← himg_pi, Finset.card_image_of_injOn hA_inj]
        · refine Finset.mem_image.mpr ⟨0, hcan'.zero_mem, funext fun j ↦ ?_⟩
          by_cases hj : j = i₀
          · subst hj
            simpa [Ψ] using stepCompressShift_zero ks kr
          · simp [Ψ, hj]
        · intro w hw j
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
          by_cases hj : j = i₀
          · subst hj; simpa [Ψ] using stepCompressShift_nonneg (b j) (hcan'.nonneg hb j)
          · simpa [Ψ, hj] using hcan'.nonneg hb j
      have hB_sub_of : ∀ {𝒜 ℬ : Finset (Fin d → ℤ)},
          IsValidTiling 𝒜 ℬ (Fintype.piFinset As) →
          IsCanonical ℬ →
          (ℬ : Set (Fin d → ℤ)) ⊆ UBd := by
        intro 𝒜 ℬ hT' hcan' b hb
        have h1_pi : (fun _ : Fin d ↦ (1 : ℤ)) ∈ Fintype.piFinset As :=
          Fintype.mem_piFinset.mpr fun i ↦ one_mem_fst_of_mem_tilings_interval (hpi i)
        obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Finset.mem_add.mp (hT'.add_eq.symm ▸ h1_pi)
        have ha₁_sub : a₁ ∈ Fintype.piFinset As := by simpa using hT'.add_mem ha₁ hcan'.zero_mem
        have ha₁_eq : a₁ = fun _ : Fin d ↦ (1 : ℤ) := funext fun i ↦ by
          have ha_ge1 : 1 ≤ a₁ i :=
            (mem_interval.mp (subset_of_mem_tilings (hpi i)
              (Fintype.mem_piFinset.mp ha₁_sub i))).1
          have hb_ge0 : 0 ≤ b₁ i := hcan'.nonneg hb₁ i
          have hsum_i : a₁ i + b₁ i = 1 := congr_fun hab₁ i
          omega
        have h1_𝒜 : (fun _ : Fin d ↦ (1 : ℤ)) ∈ 𝒜 := ha₁_eq ▸ ha₁
        have h1b : (fun _ : Fin d ↦ (1 : ℤ)) + b ∈ Fintype.piFinset As := hT'.add_mem h1_𝒜 hb
        have h1b_i₀ : 1 + b i₀ ∈ As i₀ := Fintype.mem_piFinset.mp h1b i₀
        simpa [UBd, UB, add_sub_cancel_left] using hmod_i₀ (1 + b i₀) h1b_i₀
      let g : Finset (Fin d → ℤ) × Finset (Fin d → ℤ) →
          Finset (Fin d → ℤ) × Finset (Fin d → ℤ) :=
        fun p ↦ (p.1.image Φ, p.2.image Ψ)
      refine ⟨fun {α'} hα' ↦ ?_, fun {α'} hα' ↦ ?_⟩
      · have hstep_proj :
            (projTilings α' (Fintype.piFinset As)).card ≤
              (projTilings α' (Fintype.piFinset As')).card := by
          refine Finset.card_le_card_of_injOn g ?_ ?_
          · rintro ⟨𝒜, ℬ⟩ hAB
            have hAB' : (𝒜, ℬ) ∈ projTilings α' (Fintype.piFinset As) := Finset.mem_coe.mp hAB
            obtain ⟨hT', hcan', hproj'⟩ := (mem_projTilings hd hα').mp hAB'
            have h𝒜_sub : 𝒜 ⊆ Fintype.piFinset As := by
              intro a ha; simpa using hT'.add_mem ha hcan'.zero_mem
            obtain ⟨hTv, hcanv⟩ := hstep_valid hT' hcan' (hB_sub_of hT' hcan')
            refine Finset.mem_coe.mpr ((mem_projTilings hd hα').mpr ⟨hTv, hcanv, fun j ↦ ?_⟩)
            dsimp only [g]
            by_cases hj : j = i₀
            · subst hj
              have himg_j : ((𝒜.image Φ).image (fun v ↦ v j)) =
                  (𝒜.image (fun v ↦ v j)).image φ := by
                ext z; simp only [Finset.mem_image]
                constructor
                · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
                  exact ⟨a j, ⟨a, ha, rfl⟩, by simp [Φ]⟩
                · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
                  exact ⟨Φ a, ⟨a, ha, rfl⟩, by simp [Φ]⟩
              have hproj_sub : (𝒜.image (fun v ↦ v j) : Set ℤ) ⊆ UA := by
                intro z hz
                obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
                exact hmod_i₀ (a j) (Fintype.mem_piFinset.mp (h𝒜_sub ha) j)
              rw [himg_j, Finset.card_image_of_injOn (hφ_inj.mono hproj_sub), hproj' j]
            · have himg_j : ((𝒜.image Φ).image (fun v ↦ v j)) = 𝒜.image (fun v ↦ v j) := by
                ext z; simp only [Finset.mem_image]
                constructor
                · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by simp [Φ, hj]⟩
                · rintro ⟨a, ha, rfl⟩; exact ⟨Φ a, ⟨a, ha, rfl⟩, by simp [Φ, hj]⟩
              rw [himg_j, hproj' j]
          · rintro ⟨𝒜₁, ℬ₁⟩ h₁ ⟨𝒜₂, ℬ₂⟩ h₂ heq
            have h₁' := (mem_projTilings hd hα').mp (Finset.mem_coe.mp h₁)
            have h₂' := (mem_projTilings hd hα').mp (Finset.mem_coe.mp h₂)
            have h𝒜₁ : (𝒜₁ : Set (Fin d → ℤ)) ⊆ UAd := (fun a ha ↦ by
              simpa using h₁'.1.add_mem ha h₁'.2.1.zero_mem) |>
              (fun hsub' ↦ Finset.coe_subset.mpr hsub' |>.trans hA_sub_UAd)
            have h𝒜₂ : (𝒜₂ : Set (Fin d → ℤ)) ⊆ UAd := (fun a ha ↦ by
              simpa using h₂'.1.add_mem ha h₂'.2.1.zero_mem) |>
              (fun hsub' ↦ Finset.coe_subset.mpr hsub' |>.trans hA_sub_UAd)
            exact Prod.ext
              (eq_of_image_eq_of_injOn hΦ_inj h𝒜₁ h𝒜₂ (congrArg Prod.fst heq))
              (eq_of_image_eq_of_injOn hΨ_inj (hB_sub_of h₁'.1 h₁'.2.1)
                (hB_sub_of h₂'.1 h₂'.2.1) (congrArg Prod.snd heq))
        exact le_trans hstep_proj (hih.1 hα')
      · have hstep_til :
            (tilings α' (Fintype.piFinset As)).card ≤
              (tilings α' (Fintype.piFinset As')).card := by
          refine Finset.card_le_card_of_injOn g ?_ ?_
          · rintro ⟨𝒜, ℬ⟩ hAB
            have hAB' : (𝒜, ℬ) ∈ tilings α' (Fintype.piFinset As) := Finset.mem_coe.mp hAB
            obtain ⟨hT', hcan', hcard'⟩ := (mem_tilings hα').mp hAB'
            have h𝒜_sub : 𝒜 ⊆ Fintype.piFinset As := subset_of_mem_tilings hAB'
            have h𝒜_inj := hΦ_inj.mono (Finset.coe_subset.mpr h𝒜_sub |>.trans hA_sub_UAd)
            obtain ⟨hTv, hcanv⟩ := hstep_valid hT' hcan' (hB_sub_of hT' hcan')
            refine Finset.mem_coe.mpr ((mem_tilings hα').mpr ⟨hTv, hcanv, ?_⟩)
            dsimp only [g]
            rw [Finset.card_image_of_injOn h𝒜_inj, hcard']
          · rintro ⟨𝒜₁, ℬ₁⟩ h₁ ⟨𝒜₂, ℬ₂⟩ h₂ heq
            have h₁' := (mem_tilings hα').mp (Finset.mem_coe.mp h₁)
            have h₂' := (mem_tilings hα').mp (Finset.mem_coe.mp h₂)
            have h𝒜₁ : (𝒜₁ : Set (Fin d → ℤ)) ⊆ UAd :=
              Finset.coe_subset.mpr (subset_of_mem_tilings (Finset.mem_coe.mp h₁)) |>.trans
                hA_sub_UAd
            have h𝒜₂ : (𝒜₂ : Set (Fin d → ℤ)) ⊆ UAd :=
              Finset.coe_subset.mpr (subset_of_mem_tilings (Finset.mem_coe.mp h₂)) |>.trans
                hA_sub_UAd
            exact Prod.ext
              (eq_of_image_eq_of_injOn hΦ_inj h𝒜₁ h𝒜₂ (congrArg Prod.fst heq))
              (eq_of_image_eq_of_injOn hΨ_inj (hB_sub_of h₁'.1 h₁'.2.1)
                (hB_sub_of h₂'.1 h₂'.2.1) (congrArg Prod.snd heq))
        exact le_trans hstep_til (hih.2 hα')

/-- Corollary: for $n_i, \alpha_i, \alpha'_i \in \mathbb{Z}^+$ ($d \ge 1$)
and any $(A, B) \in \mathcal{T}((\alpha_1, \dots, \alpha_d), [n_1] \times \dots \times [n_d])$,
$$|\mathcal{T}((\alpha'_1, \dots, \alpha'_d), A)| \le
  |\mathcal{T}((\alpha'_1, \dots, \alpha'_d), [\alpha_1] \times \dots \times [\alpha_d])|.$$ -/
theorem cor_dTileTiling {d : ℕ} (hd : 0 < d) {n α α' : Fin d → ℕ}
    (hn : ∀ i, 0 < n i) (hα : ∀ i, 0 < α i) (hα' : ∀ i, 0 < α' i)
    {A B : Finset (Fin d → ℤ)} (hp : (A, B) ∈ projTilings α (box n)) :
    (projTilings α' A).card ≤ (projTilings α' (box α)).card := by
  obtain ⟨As, Bs, rfl, _, hpi⟩ := (mem_projTilings_box hd hα hn).mp hp
  exact (card_tile_compression_aux hd hα rfl hn hpi).1 hα'

/-- Unprojected $d$-dimensional tile compression inequality: for any
$(A, B) \in \mathcal{T}((\alpha_1, \dots, \alpha_d), [n_1] \times \dots \times [n_d])$ and
$\alpha' > 0$, $|\mathcal{T}(\alpha', A)| \le |\mathcal{T}(\alpha', [\alpha_1] \times \dots
\times [\alpha_d])|$. -/
theorem card_tilings_tile_le_box {d : ℕ} (hd : 0 < d) {n α : Fin d → ℕ}
    (hn : ∀ i, 0 < n i) (hα : ∀ i, 0 < α i) {α' : ℕ} (hα' : 0 < α')
    {A B : Finset (Fin d → ℤ)} (hp : (A, B) ∈ projTilings α (box n)) :
    (tilings α' A).card ≤ (tilings α' (box α)).card := by
  obtain ⟨As, Bs, rfl, _, hpi⟩ := (mem_projTilings_box hd hα hn).mp hp
  exact (card_tile_compression_aux hd hα rfl hn hpi).2 hα'

end Papers.arxiv_2303_06717
