module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.NagellTotient
public import PaperLib.NumberTheory.Jacobsthal.Basic
public import Papers.arxiv_2311_06873.Defs
public import Papers.arxiv_2311_06873.GeneralCounting
public import Papers.arxiv_2311_06873.SquarefreeUnits
public import Papers.arxiv_2311_06873.MainFormula
public import Papers.arxiv_2311_06873.PrimorialGaps
import PaperLib.NumberTheory.Jacobsthal.UpperBound
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Interior-Unit Counts for Gaps of Length `N` and Nagell Totient Partitions

Formalization of Section 5 (`NCONS_NNTDM.tex:668-763`, added in `arXiv:2311.06873v3`) together with
`gapCountK_90_primorial_43_pos` (`NCONS_NNTDM.tex:663`) of Steven Brown, *Distance between
consecutive elements of the multiplicative group of integers modulo $n$* (`arXiv:2311.06873`):

* Definitions of `gapInteriorConfig`, `gapInteriorX` (`X(N, i)`), `gapInteriorM` (`M(N, i)`), and
  the forward-arc variant `gapInteriorFwdM`.
* Lemma `lem:rel_M_X` (`eq:rel_M_X`) and Theorem `thm:formula_MNi` (`eq:formula_MNi`):
  unconditional formulas for `gapInteriorFwdM`, repaired versions for `gapInteriorM` under the
  complementary-arc condition, Jacobsthal bound, and primorial regime `0 < a < p`, plus Case-2
  counterexamples and disproofs at `p = 5, P = 30, a = 12, i = 0`.
* Proposition `eq:sum_M` and its Remark / Alternative Proof partitioning `nagellPairSet` by
  `nagellPartSet`, together with repaired identities and the `p = 5, P = 30, a = 12`
  counterexample and disproof.
* Non-degenerate witness `interiorGaps_witness` (`p = 5, P = 30, a = 3, N = 6`) and positivity of
  `gapCountK 90 (primorial 43)` via Jacobsthal's upper bound.

All definitions and theorems are verified under standard Lean axioms.
-/

open PaperLib

namespace Papers.arxiv_2311_06873

public section

/-! ### Definitions `gapInteriorConfig`, `gapInteriorX`, `gapInteriorM`, and `gapInteriorFwdM` -/

/-- The configuration `Y ∪ {0, N}` in `ZMod P` associated with interior even offsets `Y`. -/
def gapInteriorConfig (P N : ℕ) (Y : Finset ℕ) : Finset (ZMod P) :=
  Y.image (Nat.cast : ℕ → ZMod P) ∪ {0, (N : ZMod P)}

/-- Definitional unfolding of `gapInteriorConfig`. -/
theorem gapInteriorConfig_def (P N : ℕ) (Y : Finset ℕ) :
    gapInteriorConfig P N Y = Y.image (Nat.cast : ℕ → ZMod P) ∪ {0, (N : ZMod P)} := by
  rfl

/-- Membership characterization for `gapInteriorConfig`. -/
@[simp]
theorem mem_gapInteriorConfig_iff {P N : ℕ} {Y : Finset ℕ} {z : ZMod P} :
    z ∈ gapInteriorConfig P N Y ↔ (∃ y ∈ Y, (y : ZMod P) = z) ∨ z = 0 ∨ z = (N : ZMod P) := by
  simp only [gapInteriorConfig_def, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]

/-- Every `gapInteriorConfig P N Y` contains `0`, hence is a configuration. -/
theorem isConfiguration_gapInteriorConfig (P N : ℕ) (Y : Finset ℕ) :
    IsConfiguration (gapInteriorConfig P N Y) :=
  isConfiguration_iff.mpr (mem_gapInteriorConfig_iff.mpr (Or.inr (Or.inl rfl)))

/-- The configuration length of `gapInteriorConfig P (2 * a) Y` equals `2 * a` whenever
`2 * a < P` and `Y ⊆ evenMid a`. -/
theorem configLen_gapInteriorConfig_eq {P a : ℕ} (h2aP : 2 * a < P)
    {Y : Finset ℕ} (hY : Y ⊆ evenMid a) :
    configLen (gapInteriorConfig P (2 * a) Y) = 2 * a := by
  apply le_antisymm
  · rw [configLen_le_iff]
    intro t ht
    rcases mem_gapInteriorConfig_iff.mp ht with ⟨y, hy, rfl⟩ | rfl | rfl
    · have hy2a : y < 2 * a := (mem_evenMid_iff.mp (hY hy)).2.2
      rw [ZMod.val_natCast_of_lt (lt_trans hy2a h2aP)]
      exact le_of_lt hy2a
    · simp
    · rw [ZMod.val_natCast_of_lt h2aP]
  · have hmem : ((2 * a : ℕ) : ZMod P) ∈ gapInteriorConfig P (2 * a) Y :=
      mem_gapInteriorConfig_iff.mpr (Or.inr (Or.inr rfl))
    have hle := val_le_configLen hmem
    rwa [ZMod.val_natCast_of_lt h2aP] at hle

/-- Every element of `gapInteriorConfig P (2 * a) Y` (`2 * a < P`, `Y ⊆ evenMid a`) has an even
canonical representative. -/
theorem even_val_gapInteriorConfig {P a : ℕ} (h2aP : 2 * a < P)
    {Y : Finset ℕ} (hY : Y ⊆ evenMid a) :
    ∀ t ∈ gapInteriorConfig P (2 * a) Y, Even t.val := by
  intro t ht
  rcases mem_gapInteriorConfig_iff.mp ht with ⟨y, hy, rfl⟩ | rfl | rfl
  · rcases mem_evenMid_iff.mp (hY hy) with ⟨hyeven, _, hy2a⟩
    rwa [ZMod.val_natCast_of_lt (lt_trans hy2a h2aP)]
  · simp
  · rw [ZMod.val_natCast_of_lt h2aP]
    exact even_two_mul a

/-- The sum `X(N, i)` of `ν(Y ∪ {0, N}, U(P))` over `i`-element subsets `Y ⊆ evenMid (N / 2)`. -/
def gapInteriorX (P N : ℕ) [NeZero P] (i : ℕ) : ℕ :=
  ∑ Y ∈ (evenMid (N / 2)).powersetCard i, nu (gapInteriorConfig P N Y) (unitSet P)

/-- Definitional unfolding of `gapInteriorX`. -/
theorem gapInteriorX_def (P N : ℕ) [NeZero P] (i : ℕ) :
    gapInteriorX P N i =
      ∑ Y ∈ (evenMid (N / 2)).powersetCard i, nu (gapInteriorConfig P N Y) (unitSet P) := by
  rfl

/-- At `i = 0`, `gapInteriorX P N 0` equals Nagell's totient `Nat.nagellTotient (N : ℤ) P`. -/
theorem gapInteriorX_zero (P N : ℕ) [NeZero P] :
    gapInteriorX P N 0 = Nat.nagellTotient (N : ℤ) P := by
  rw [gapInteriorX_def, Finset.powersetCard_zero, Finset.sum_singleton, nagellTotient_eq_nu_pair]
  have hcfg : gapInteriorConfig P N ∅ = ({0, ((N : ℤ) : ZMod P)} : Finset (ZMod P)) := by
    ext z; simp
  rw [hcfg]

/-- For `0 < a` and `a ≤ i`, `gapInteriorX P (2 * a) i` vanishes because
`(evenMid a).card = a - 1`. -/
theorem gapInteriorX_eq_zero_of_le {P a i : ℕ} [NeZero P] (ha : 0 < a) (hi : a ≤ i) :
    gapInteriorX P (2 * a) i = 0 := by
  rw [gapInteriorX_def, Nat.mul_div_right a (by decide : 0 < 2)]
  have hlt : (evenMid a).card < i := by rw [card_evenMid a]; omega
  rw [Finset.powersetCard_eq_empty.mpr hlt, Finset.sum_empty]

/-- The sum `M(N, i)` of `κ(Y ∪ {0, N}, U(P))` over `i`-element subsets `Y ⊆ evenMid (N / 2)`. -/
noncomputable def gapInteriorM (P N : ℕ) [NeZero P] (i : ℕ) : ℕ :=
  ∑ Y ∈ (evenMid (N / 2)).powersetCard i, kappa (gapInteriorConfig P N Y) (unitSet P)

/-- Definitional unfolding of `gapInteriorM`. -/
theorem gapInteriorM_def (P N : ℕ) [NeZero P] (i : ℕ) :
    gapInteriorM P N i =
      ∑ Y ∈ (evenMid (N / 2)).powersetCard i, kappa (gapInteriorConfig P N Y) (unitSet P) := by
  rfl

/-- The forward-arc interior count summing `fwdKappa (Y ∪ {0, N}, U(P))` over `i`-element subsets
`Y ⊆ evenMid (N / 2)`. -/
def gapInteriorFwdM (P N : ℕ) [NeZero P] (i : ℕ) : ℕ :=
  ∑ Y ∈ (evenMid (N / 2)).powersetCard i, fwdKappa (gapInteriorConfig P N Y) (unitSet P)

/-- Definitional unfolding of `gapInteriorFwdM`. -/
theorem gapInteriorFwdM_def (P N : ℕ) [NeZero P] (i : ℕ) :
    gapInteriorFwdM P N i =
      ∑ Y ∈ (evenMid (N / 2)).powersetCard i, fwdKappa (gapInteriorConfig P N Y) (unitSet P) := by
  rfl

/-- `gapInteriorFwdM P N i` never exceeds `gapInteriorM P N i`. -/
theorem gapInteriorFwdM_le_gapInteriorM (P N i : ℕ) [NeZero P] :
    gapInteriorFwdM P N i ≤ gapInteriorM P N i :=
  Finset.sum_le_sum fun Y _ ↦ fwdKappa_le_kappa (isConfiguration_gapInteriorConfig P N Y)

/-! ### Lemma `lem:rel_M_X` (`eq:rel_M_X`) and complementary-arc / Jacobsthal / primorial bridges -/

private theorem gapInteriorConfig_union_image {P N : ℕ} (Y W : Finset ℕ) :
    gapInteriorConfig P N Y ∪ W.image (Nat.cast : ℕ → ZMod P) =
      gapInteriorConfig P N (Y ∪ W) := by
  simp only [gapInteriorConfig_def, Finset.image_union]
  rw [Finset.union_right_comm]

private theorem not_mem_gapInteriorConfig_of_evenMid_sdiff {P a y : ℕ} (h2aP : 2 * a < P)
    {Y : Finset ℕ} (hY : Y ⊆ evenMid a) (hyMid : y ∈ evenMid a) (hyY : y ∉ Y) :
    (y : ZMod P) ∉ gapInteriorConfig P (2 * a) Y := by
  rcases mem_evenMid_iff.mp hyMid with ⟨_, hy0, hy2a⟩
  have hyP : y < P := lt_trans hy2a h2aP
  intro hmem
  rcases mem_gapInteriorConfig_iff.mp hmem with ⟨y', hy', hyy'⟩ | hy0' | hy2a'
  · have hy'P : y' < P := lt_trans (mem_evenMid_iff.mp (hY hy')).2.2 h2aP
    have hval := congrArg ZMod.val hyy'
    rw [ZMod.val_natCast_of_lt hy'P, ZMod.val_natCast_of_lt hyP] at hval
    exact hyY (hval ▸ hy')
  · have hval := congrArg ZMod.val hy0'
    rw [ZMod.val_natCast_of_lt hyP, ZMod.val_zero] at hval; omega
  · have hval := congrArg ZMod.val hy2a'
    rw [ZMod.val_natCast_of_lt hyP, ZMod.val_natCast_of_lt h2aP] at hval; omega

private theorem fwdKappa_gapInteriorConfig_eq_sum {P a : ℕ} [NeZero P]
    (hP2 : 2 ∣ P) (h2aP : 2 * a < P) {Y : Finset ℕ} (hY : Y ⊆ evenMid a) :
    (fwdKappa (gapInteriorConfig P (2 * a) Y) (unitSet P) : ℤ) =
      ∑ W ∈ (evenMid a \ Y).powerset,
        (-1 : ℤ) ^ W.card * (nu (gapInteriorConfig P (2 * a) (Y ∪ W)) (unitSet P) : ℤ) := by
  set T : Finset (ZMod P) := gapInteriorConfig P (2 * a) Y
  have hT : IsConfiguration T := isConfiguration_gapInteriorConfig P (2 * a) Y
  have hTlen : configLen T = 2 * a := configLen_gapInteriorConfig_eq h2aP hY
  let E_even : Finset (Finset (ZMod P)) :=
    (configCompl T).powerset.filter fun Z ↦ ∀ z ∈ Z, Even z.val
  have hfilt :
      (∑ Z ∈ (configCompl T).powerset,
          (-1 : ℤ) ^ Z.card * (nu (T ∪ Z) (unitSet P) : ℤ)) =
        ∑ Z ∈ E_even, (-1 : ℤ) ^ Z.card * (nu (T ∪ Z) (unitSet P) : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun Z hZ hnot ↦ ?_
    obtain ⟨z, hzZ, hzodd⟩ : ∃ z ∈ Z, Odd z.val := by
      by_contra hno; push Not at hno; exact hnot (Finset.mem_filter.mpr ⟨hZ, hno⟩)
    rw [nu_unitSet_eq_zero_of_exists_odd hP2 hT.union_left
      ⟨z, Finset.mem_union_right T hzZ, hzodd⟩, Nat.cast_zero, mul_zero]
  have himg_val {W : Finset ℕ} (hW : W ⊆ evenMid a \ Y) :
      (W.image (Nat.cast : ℕ → ZMod P)).image ZMod.val = W := by
    ext w; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rwa [ZMod.val_natCast_of_lt
        (lt_trans (mem_evenMid_iff.mp (Finset.mem_sdiff.mp (hW hu)).1).2.2 h2aP)]
    · intro hw
      exact ⟨(w : ZMod P), ⟨w, hw, rfl⟩, ZMod.val_natCast_of_lt
        (lt_trans (mem_evenMid_iff.mp (Finset.mem_sdiff.mp (hW hw)).1).2.2 h2aP)⟩
  have hcard_img {W : Finset ℕ} (hW : W ⊆ evenMid a \ Y) :
      (W.image (Nat.cast : ℕ → ZMod P)).card = W.card := by
    rw [← Finset.card_image_of_injective _ (ZMod.val_injective P), himg_val hW]
  rw [fwdKappa_eq_alternating_sum, hfilt]
  symm
  refine Finset.sum_bij (fun W _ ↦ W.image (Nat.cast : ℕ → ZMod P)) ?_ ?_ ?_ ?_
  · intro W hW
    have hWsub : W ⊆ evenMid a \ Y := Finset.mem_powerset.mp hW
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rcases Finset.mem_sdiff.mp (hWsub hw) with ⟨hwMid, hwY⟩
      have hw2a : w < 2 * a := (mem_evenMid_iff.mp hwMid).2.2
      rw [mem_configCompl_iff, hTlen, ZMod.val_natCast_of_lt (lt_trans hw2a h2aP)]
      exact ⟨not_mem_gapInteriorConfig_of_evenMid_sdiff h2aP hY hwMid hwY, hw2a⟩
    · rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rcases mem_evenMid_iff.mp (Finset.mem_sdiff.mp (hWsub hw)).1 with ⟨hweven, _, hw2a⟩
      rwa [ZMod.val_natCast_of_lt (lt_trans hw2a h2aP)]
  · intro W₁ hW₁ W₂ hW₂ heq
    rw [← himg_val (Finset.mem_powerset.mp hW₁), heq, himg_val (Finset.mem_powerset.mp hW₂)]
  · intro Z hZ
    rcases Finset.mem_filter.mp hZ with ⟨hZmem, hZeven⟩
    have hZsub : Z ⊆ configCompl T := Finset.mem_powerset.mp hZmem
    refine ⟨Z.image ZMod.val, Finset.mem_powerset.mpr fun m hm ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩
      rcases mem_configCompl_iff.mp (hZsub hz) with ⟨hznotT, hzlt⟩
      rw [hTlen] at hzlt
      have hz0 : 0 < z.val := Nat.pos_of_ne_zero fun hv ↦
        hznotT (ZMod.val_injective P (hv.trans ZMod.val_zero.symm) ▸ isConfiguration_iff.mp hT)
      refine Finset.mem_sdiff.mpr ⟨mem_evenMid_iff.mpr ⟨hZeven z hz, hz0, hzlt⟩, fun hzY ↦ ?_⟩
      exact hznotT (mem_gapInteriorConfig_iff.mpr (Or.inl ⟨z.val, hzY, ZMod.natCast_zmod_val z⟩))
    · ext z; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ by simpa [← h] using hw,
        fun hz ↦ ⟨z.val, ⟨z, hz, rfl⟩, ZMod.natCast_zmod_val z⟩⟩
  · intro W hW
    rw [hcard_img (Finset.mem_powerset.mp hW), gapInteriorConfig_union_image]

/-- Exact inclusion-exclusion and binomial relationship (`lem:rel_M_X` / `eq:rel_M_X`) for
`gapInteriorFwdM` when `2 ∣ P` and `2 * a < P`. -/
theorem gapInteriorFwdM_eq_rel_sum {P a : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    (h2aP : 2 * a < P) (i : ℕ) :
    (gapInteriorFwdM P (2 * a) i : ℤ) =
      ∑ k ∈ Finset.Iic (a - 1 - i),
        (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) * (gapInteriorX P (2 * a) (i + k) : ℤ) := by
  let g : Finset ℕ → ℤ := fun S ↦ (nu (gapInteriorConfig P (2 * a) S) (unitSet P) : ℤ)
  have hfiber : ∀ Y ∈ (evenMid a).powersetCard i,
      (∑ W ∈ (evenMid a \ Y).powerset, (-1 : ℤ) ^ W.card * g (Y ∪ W)) =
        ∑ k ∈ Finset.Iic (a - 1 - i), ∑ W ∈ (evenMid a \ Y).powersetCard k,
          (-1 : ℤ) ^ k * g (Y ∪ W) := by
    intro Y hY
    rcases Finset.mem_powersetCard.mp hY with ⟨hYsub, hYcard⟩
    have hcard_sdiff : (evenMid a \ Y).card = a - 1 - i := by
      rw [Finset.card_sdiff_of_subset hYsub, card_evenMid, hYcard]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Iic (a - 1 - i))]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (Finset.ext fun W ↦ ?_)
        fun W hW ↦ by rw [(Finset.mem_powersetCard.mp hW).2]
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    · intro W hW
      rw [Finset.mem_Iic, ← hcard_sdiff]
      exact Finset.card_le_card (Finset.mem_powerset.mp hW)
  have hswap : ∀ k ∈ Finset.Iic (a - 1 - i),
      (∑ Y ∈ (evenMid a).powersetCard i, ∑ W ∈ (evenMid a \ Y).powersetCard k, g (Y ∪ W)) =
        ((i + k).choose k : ℤ) * (gapInteriorX P (2 * a) (i + k) : ℤ) := by
    intro k _
    have hsig :
        (∑ Y ∈ (evenMid a).powersetCard i, ∑ W ∈ (evenMid a \ Y).powersetCard k, g (Y ∪ W)) =
          ∑ T ∈ (evenMid a).powersetCard (i + k), ∑ _Y ∈ T.powersetCard i, g T := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨Y, W⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hY, hW⟩
        rcases Finset.mem_powersetCard.mp hY with ⟨hYsub, hYcard⟩
        rcases Finset.mem_powersetCard.mp hW with ⟨hWsub, hWcard⟩
        have hdisj : Disjoint Y W := Disjoint.mono_right hWsub disjoint_sdiff_self_right
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.union_subset hYsub (hWsub.trans Finset.sdiff_subset), ?_⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hYcard⟩⟩
        rw [Finset.card_union_of_disjoint hdisj, hYcard, hWcard]
      · rintro ⟨Y₁, W₁⟩ hp₁ ⟨Y₂, W₂⟩ hp₂ heq
        have hY12 : Y₁ = Y₂ := congrArg Sigma.snd heq
        have hU12 : Y₁ ∪ W₁ = Y₂ ∪ W₂ := congrArg Sigma.fst heq
        have hd₁ : Disjoint Y₁ W₁ := Disjoint.mono_right
          (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).2).1 disjoint_sdiff_self_right
        have hd₂ : Disjoint Y₂ W₂ := Disjoint.mono_right
          (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).2).1 disjoint_sdiff_self_right
        have hW12 : W₁ = W₂ := by
          calc W₁ = (Y₁ ∪ W₁) \ Y₁ := (Finset.union_sdiff_cancel_left hd₁).symm
            _ = (Y₂ ∪ W₂) \ Y₂ := by rw [hU12, hY12]
            _ = W₂ := Finset.union_sdiff_cancel_left hd₂
        exact Sigma.ext hY12 (by subst hY12; rw [hW12])
      · rintro ⟨T, Y⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hT, hY⟩
        rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        rcases Finset.mem_powersetCard.mp hY with ⟨hYsub, hYcard⟩
        refine ⟨⟨Y, T \ Y⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hYsub.trans hTsub, hYcard⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hTsub Finset.Subset.rfl, ?_⟩⟩,
          Sigma.ext (Finset.union_sdiff_of_subset hYsub) HEq.rfl⟩
        rw [Finset.card_sdiff_of_subset hYsub, hTcard, hYcard, Nat.add_sub_cancel_left]
      · rintro ⟨Y, W⟩ _; rfl
    rw [hsig, gapInteriorX_def, Nat.mul_div_right a (by decide : 0 < 2), Nat.cast_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hT).2,
      nsmul_eq_mul, ← Nat.choose_symm (by omega : i ≤ i + k), Nat.add_sub_cancel_left]
  rw [gapInteriorFwdM_def, Nat.mul_div_right a (by decide : 0 < 2), Nat.cast_sum]
  calc
    (∑ Y ∈ (evenMid a).powersetCard i,
        (fwdKappa (gapInteriorConfig P (2 * a) Y) (unitSet P) : ℤ))
        = ∑ Y ∈ (evenMid a).powersetCard i, ∑ k ∈ Finset.Iic (a - 1 - i),
            ∑ W ∈ (evenMid a \ Y).powersetCard k, (-1 : ℤ) ^ k * g (Y ∪ W) := by
          refine Finset.sum_congr rfl fun Y hY ↦ ?_
          rw [fwdKappa_gapInteriorConfig_eq_sum hP2 h2aP (Finset.mem_powersetCard.mp hY).1]
          exact hfiber Y hY
    _ = ∑ k ∈ Finset.Iic (a - 1 - i), (-1 : ℤ) ^ k *
          ∑ Y ∈ (evenMid a).powersetCard i, ∑ W ∈ (evenMid a \ Y).powersetCard k, g (Y ∪ W) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ by simp_rw [Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun k hk ↦ by rw [hswap k hk, mul_assoc]

/-- Under the complementary-arc condition on all `Y ∈ (evenMid a).powersetCard i`,
`gapInteriorM P (2 * a) i` agrees with `gapInteriorFwdM P (2 * a) i`. -/
theorem gapInteriorM_eq_gapInteriorFwdM_of_complementary_arc {P a i : ℕ} [NeZero P]
    (h2aP : 2 * a < P)
    (harc : ∀ Y ∈ (evenMid a).powersetCard i,
      ∀ x ∈ consecCore (gapInteriorConfig P (2 * a) Y) (unitSet P),
        ∃ w ∈ unitSet P, 2 * a < (w - x).val) :
    gapInteriorM P (2 * a) i = gapInteriorFwdM P (2 * a) i := by
  rw [gapInteriorM_def, gapInteriorFwdM_def, Nat.mul_div_right a (by decide : 0 < 2)]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  rw [kappa_def, fwdKappa_def, consecCore_eq_fwdConsecCore_of_complementary_arc
    (isConfiguration_gapInteriorConfig P (2 * a) Y)
    ((configLen_gapInteriorConfig_eq h2aP (Finset.mem_powersetCard.mp hY).1).symm ▸ harc Y hY)]

/-- Under the Jacobsthal bound `2 * a + Nat.jacobsthal P < P`, `gapInteriorM P (2 * a) i` agrees
with `gapInteriorFwdM P (2 * a) i`. -/
theorem gapInteriorM_eq_gapInteriorFwdM_of_jacobsthal {P a i : ℕ} [NeZero P]
    (hL : 2 * a + Nat.jacobsthal P < P) :
    gapInteriorM P (2 * a) i = gapInteriorFwdM P (2 * a) i := by
  have hjac_pos : 0 < Nat.jacobsthal P := Nat.jacobsthal_pos (NeZero.pos P)
  exact gapInteriorM_eq_gapInteriorFwdM_of_complementary_arc (by omega)
    fun _ _ x _ ↦ exists_unit_in_complementary_arc_of_jacobsthal hL x

private theorem two_mul_lt_primorial_of_ne_two {p a : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hap : a < p) : 2 * a < primorial p := by
  by_cases hp3 : p = 3
  · subst hp3
    have hprim3 : primorial 3 = 6 := by decide
    rw [hprim3]
    omega
  · have hp5 : 5 ≤ p := by
      have := hp.two_le
      have : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
      omega
    have hL := two_mul_add_jacobsthal_primorial_lt hp hp5 hap
    omega

private theorem gapInteriorM_eq_gapInteriorFwdM_two (i : ℕ) :
    gapInteriorM 2 2 i = gapInteriorFwdM 2 2 i := by
  rw [gapInteriorM_def, gapInteriorFwdM_def, show 2 / 2 = 1 from rfl]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hY0 : Y = ∅ := Finset.subset_empty.mp
    ((Finset.card_eq_zero.mp (card_evenMid 1)) ▸ (Finset.mem_powersetCard.mp hY).1)
  subst hY0
  have hcfg : gapInteriorConfig 2 2 ∅ = ({0} : Finset (ZMod 2)) := by
    decide
  rw [hcfg, kappa_def, fwdKappa_def, consecCore_singleton_zero, fwdConsecCore_def,
    configCompl_singleton_zero]
  congr 1
  ext x
  simp

private theorem gapInteriorFwdM_two_zero : gapInteriorFwdM 2 2 0 = 1 := by
  have hu2 : unitSet 2 = ({1} : Finset (ZMod 2)) := by rw [unitSet_def]; decide
  have he1 : evenMid 1 = ∅ := Finset.card_eq_zero.mp (card_evenMid 1)
  rw [gapInteriorFwdM_def, show 2 / 2 = 1 from rfl, he1]
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, fwdKappa_def, fwdConsecCore_def,
    configCore_def, configCompl_def, configLen_def, hu2]
  decide

private theorem kappa_eq_fwdKappa_of_core_eq {P : ℕ} [NeZero P] {T : Finset (ZMod P)}
    (hT : IsConfiguration T) {C : Finset (ZMod P)}
    (hcore : configCore T (unitSet P) = C) (hfwd : fwdConsecCore T (unitSet P) = C) :
    kappa T (unitSet P) = fwdKappa T (unitSet P) := by
  rw [kappa_def, fwdKappa_def, Finset.Subset.antisymm
    (hfwd.symm ▸ hcore ▸ consecCore_subset_configCore T (unitSet P))
    (fwdConsecCore_subset_consecCore hT)]

private theorem gapInteriorM_eq_gapInteriorFwdM_six {a i : ℕ} (ha : 0 < a) (ha3 : a < 3) :
    gapInteriorM 6 (2 * a) i = gapInteriorFwdM 6 (2 * a) i := by
  have hu6 : unitSet 6 = ({1, 5} : Finset (ZMod 6)) := by rw [unitSet_def]; decide
  rw [gapInteriorM_def, gapInteriorFwdM_def, Nat.mul_div_right a (by decide : 0 < 2)]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hYsub := (Finset.mem_powersetCard.mp hY).1
  rcases show a = 1 ∨ a = 2 by omega with rfl | rfl
  · have hY0 : Y = ∅ := Finset.subset_empty.mp ((Finset.card_eq_zero.mp (card_evenMid 1)) ▸ hYsub)
    subst hY0
    exact kappa_eq_fwdKappa_of_core_eq (isConfiguration_gapInteriorConfig 6 2 ∅)
      (by rw [configCore_def, hu6])
      (by rw [fwdConsecCore_def, configCore_def, configCompl_def, configLen_def, hu6]; decide)
  · have heven2 : evenMid 2 = {2} := by rw [evenMid_def]; decide
    rcases Finset.subset_singleton_iff.mp (heven2 ▸ hYsub) with rfl | rfl
    · exact kappa_eq_fwdKappa_of_core_eq (isConfiguration_gapInteriorConfig 6 4 ∅)
        (by rw [configCore_def, hu6])
        (by rw [fwdConsecCore_def, configCore_def, configCompl_def, configLen_def, hu6]; decide)
    · have hcore : configCore (gapInteriorConfig 6 4 {2}) (unitSet 6) = ∅ := by
        rw [configCore_def, hu6]; decide
      exact kappa_eq_fwdKappa_of_core_eq (isConfiguration_gapInteriorConfig 6 4 {2}) hcore
        (Finset.eq_empty_of_forall_notMem fun x hx ↦
          Finset.notMem_empty x ((hcore ▸ fwdConsecCore_subset_configCore _ _) hx))

/-- In the primorial regime `P = primorial p` with `p.Prime` and `0 < a < p`,
`gapInteriorM P (2 * a) i` coincides with `gapInteriorFwdM P (2 * a) i`. -/
theorem gapInteriorM_eq_gapInteriorFwdM_primorial {p P a i : ℕ} [NeZero P]
    (hp : p.Prime) (hP : P = primorial p) (ha : 0 < a) (hap : a < p) :
    gapInteriorM P (2 * a) i = gapInteriorFwdM P (2 * a) i := by
  by_cases hp2 : p = 2
  · subst hp2
    have ha1 : a = 1 := by omega
    have hP2' : P = 2 := hP.trans (by decide)
    subst ha1 hP2'
    exact gapInteriorM_eq_gapInteriorFwdM_two i
  · subst hP
    by_cases hp3 : p = 3
    · subst hp3
      have hP6 : primorial 3 = 6 := by decide
      simp only [hP6]
      exact gapInteriorM_eq_gapInteriorFwdM_six ha hap
    · have hp5 : 5 ≤ p := by
        have := hp.two_le; have : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide); omega
      exact gapInteriorM_eq_gapInteriorFwdM_of_jacobsthal
        (two_mul_add_jacobsthal_primorial_lt hp hp5 hap)

/-- Repaired `lem:rel_M_X` under the complementary-arc condition. -/
theorem gapInteriorM_eq_rel_sum_of_complementary_arc {P a i : ℕ} [NeZero P]
    (hP2 : 2 ∣ P) (h2aP : 2 * a < P)
    (harc : ∀ Y ∈ (evenMid a).powersetCard i,
      ∀ x ∈ consecCore (gapInteriorConfig P (2 * a) Y) (unitSet P),
        ∃ w ∈ unitSet P, 2 * a < (w - x).val) :
    (gapInteriorM P (2 * a) i : ℤ) =
      ∑ k ∈ Finset.Iic (a - 1 - i),
        (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) * (gapInteriorX P (2 * a) (i + k) : ℤ) := by
  rw [gapInteriorM_eq_gapInteriorFwdM_of_complementary_arc h2aP harc]
  exact gapInteriorFwdM_eq_rel_sum hP2 h2aP i

/-- Repaired `lem:rel_M_X` under the Jacobsthal bound `2 * a + Nat.jacobsthal P < P`. -/
theorem gapInteriorM_eq_rel_sum_of_jacobsthal {P a i : ℕ} [NeZero P]
    (hP2 : 2 ∣ P) (hL : 2 * a + Nat.jacobsthal P < P) :
    (gapInteriorM P (2 * a) i : ℤ) =
      ∑ k ∈ Finset.Iic (a - 1 - i),
        (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) * (gapInteriorX P (2 * a) (i + k) : ℤ) := by
  have hjac_pos : 0 < Nat.jacobsthal P := Nat.jacobsthal_pos (NeZero.pos P)
  rw [gapInteriorM_eq_gapInteriorFwdM_of_jacobsthal hL]
  exact gapInteriorFwdM_eq_rel_sum hP2 (by omega) i

/-- Repaired `lem:rel_M_X` in the primorial regime `P = primorial p` for all primes `p` and
`0 < a < p`, `i < a`. -/
theorem gapInteriorM_primorial_eq_rel_sum {p P a i : ℕ} [NeZero P]
    (hp : p.Prime) (hP : P = primorial p) (ha : 0 < a) (hap : a < p) (hi : i < a) :
    (gapInteriorM P (2 * a) i : ℤ) =
      ∑ k ∈ Finset.Iic (a - 1 - i),
        (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) * (gapInteriorX P (2 * a) (i + k) : ℤ) := by
  by_cases hp2 : p = 2
  · subst hp2
    have ha1 : a = 1 := by omega
    have hi0 : i = 0 := by omega
    have hP2' : P = 2 := hP.trans (by decide)
    subst ha1 hi0 hP2'
    rw [show 2 * 1 = 2 from rfl, gapInteriorM_eq_gapInteriorFwdM_two 0, gapInteriorFwdM_two_zero]
    have hx0 : gapInteriorX 2 2 0 = 1 := by
      rw [gapInteriorX_zero]
      exact (Nat.nagellTotient_prime 2 Nat.prime_two).trans (by decide)
    simp only [Nat.sub_self, Finset.Iic_zero, Finset.sum_singleton, pow_zero, add_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, hx0]
  · subst hP
    rw [gapInteriorM_eq_gapInteriorFwdM_primorial hp rfl ha hap]
    exact gapInteriorFwdM_eq_rel_sum (Nat.prime_two.dvd_primorial_iff.mpr hp.two_le)
      (two_mul_lt_primorial_of_ne_two hp hp2 hap) i

/-! ### Theorem `thm:formula_MNi` (`eq:formula_MNi`) -/

/-- Unconditional squarefree sum-product formula for `gapInteriorFwdM` (`thm:formula_MNi`). -/
theorem gapInteriorFwdM_eq_sum_prod {P a : ℕ} [NeZero P] (hP : Squarefree P)
    (hP2 : 2 ∣ P) (h2aP : 2 * a < P) (i : ℕ) :
    (gapInteriorFwdM P (2 * a) i : ℤ) =
      ∑ k ∈ Finset.Iic (a - 1 - i),
        (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) *
          ∑ Y ∈ (evenMid a).powersetCard (i + k),
            ∏ q ∈ P.primeFactors,
              ((q : ℤ) - ((configModDivisor q (gapInteriorConfig P (2 * a) Y)).card : ℤ)) := by
  rw [gapInteriorFwdM_eq_rel_sum hP2 h2aP i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [gapInteriorX_def, Nat.mul_div_right a (by decide : 0 < 2), Nat.cast_sum]
  exact Finset.sum_congr rfl fun Y _ ↦ nu_unitSet_of_squarefree_int hP _

/-- Repaired `thm:formula_MNi` under the complementary-arc condition. -/
theorem gapInteriorM_eq_sum_prod_of_complementary_arc {P a i : ℕ} [NeZero P]
    (hP : Squarefree P) (hP2 : 2 ∣ P) (h2aP : 2 * a < P)
    (harc : ∀ Y ∈ (evenMid a).powersetCard i,
      ∀ x ∈ consecCore (gapInteriorConfig P (2 * a) Y) (unitSet P),
        ∃ w ∈ unitSet P, 2 * a < (w - x).val) :
    (gapInteriorM P (2 * a) i : ℤ) =
      ∑ k ∈ Finset.Iic (a - 1 - i),
        (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) *
          ∑ Y ∈ (evenMid a).powersetCard (i + k),
            ∏ q ∈ P.primeFactors,
              ((q : ℤ) - ((configModDivisor q (gapInteriorConfig P (2 * a) Y)).card : ℤ)) := by
  rw [gapInteriorM_eq_gapInteriorFwdM_of_complementary_arc h2aP harc]
  exact gapInteriorFwdM_eq_sum_prod hP hP2 h2aP i

/-- Repaired `thm:formula_MNi` under the Jacobsthal bound `2 * a + Nat.jacobsthal P < P`. -/
theorem gapInteriorM_eq_sum_prod_of_jacobsthal {P a i : ℕ} [NeZero P]
    (hP : Squarefree P) (hP2 : 2 ∣ P) (hL : 2 * a + Nat.jacobsthal P < P) :
    (gapInteriorM P (2 * a) i : ℤ) =
      ∑ k ∈ Finset.Iic (a - 1 - i),
        (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) *
          ∑ Y ∈ (evenMid a).powersetCard (i + k),
            ∏ q ∈ P.primeFactors,
              ((q : ℤ) - ((configModDivisor q (gapInteriorConfig P (2 * a) Y)).card : ℤ)) := by
  have hjac_pos : 0 < Nat.jacobsthal P := Nat.jacobsthal_pos (NeZero.pos P)
  rw [gapInteriorM_eq_gapInteriorFwdM_of_jacobsthal hL]
  exact gapInteriorFwdM_eq_sum_prod hP hP2 (by omega) i

/-- Repaired `thm:formula_MNi` in the primorial regime `P = primorial p` for all primes `p` and
`0 < a < p`, `i < a`. -/
theorem gapInteriorM_primorial_eq_sum_prod {p P a i : ℕ} [NeZero P]
    (hp : p.Prime) (hP : P = primorial p) (ha : 0 < a) (hap : a < p) (hi : i < a) :
    (gapInteriorM P (2 * a) i : ℤ) =
      ∑ k ∈ Finset.Iic (a - 1 - i),
        (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) *
          ∑ Y ∈ (evenMid a).powersetCard (i + k),
            ∏ q ∈ P.primeFactors,
              ((q : ℤ) - ((configModDivisor q (gapInteriorConfig P (2 * a) Y)).card : ℤ)) := by
  rw [gapInteriorM_primorial_eq_rel_sum hp hP ha hap hi]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [gapInteriorX_def, Nat.mul_div_right a (by decide : 0 < 2), Nat.cast_sum]
  exact Finset.sum_congr rfl fun Y _ ↦ nu_unitSet_of_squarefree_int (hP ▸ squarefree_primorial p) _

/-! ### Proposition `eq:sum_M` and Remark / Alternative Proof (`nagellPairSet`, `nagellPartSet`) -/

/-- Algebraic binomial proof of `eq:sum_M` for `gapInteriorFwdM` (`2 ∣ P`, `0 < a`, `2 * a < P`).
-/
theorem sum_gapInteriorFwdM_eq_nagellTotient_alg {P a : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    (ha : 0 < a) (h2aP : 2 * a < P) :
    ∑ i ∈ Finset.range a, gapInteriorFwdM P (2 * a) i = Nat.nagellTotient (2 * a) P := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum]
  have hrel :
      (∑ i ∈ Finset.range a, (gapInteriorFwdM P (2 * a) i : ℤ)) =
        ∑ i ∈ Finset.range a, ∑ k ∈ Finset.Iic (a - 1 - i),
          (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) * (gapInteriorX P (2 * a) (i + k) : ℤ) :=
    Finset.sum_congr rfl fun i _ ↦ gapInteriorFwdM_eq_rel_sum hP2 h2aP i
  have hbij :
      (∑ i ∈ Finset.range a, ∑ k ∈ Finset.Iic (a - 1 - i),
          (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) * (gapInteriorX P (2 * a) (i + k) : ℤ)) =
        ∑ j ∈ Finset.range a, ∑ k ∈ Finset.Iic j,
          (-1 : ℤ) ^ k * (j.choose k : ℤ) * (gapInteriorX P (2 * a) j : ℤ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Iic] at hp ⊢
      omega
    · rintro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ heq
      have hk : k₁ = k₂ := congrArg Sigma.snd heq
      have hsum : i₁ + k₁ = i₂ + k₂ := congrArg Sigma.fst heq
      exact Sigma.ext (by change i₁ = i₂; omega) (by rw [hk])
    · rintro ⟨j, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Iic] at hp
      refine ⟨⟨j - k, k⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_Iic.mpr (by dsimp only; omega)⟩,
        Sigma.ext (Nat.sub_add_cancel hp.2) HEq.rfl⟩
    · rintro ⟨i, k⟩ _; rfl
  rw [hrel, hbij]
  have hinner : ∀ j : ℕ,
      (∑ k ∈ Finset.Iic j, (-1 : ℤ) ^ k * (j.choose k : ℤ) * (gapInteriorX P (2 * a) j : ℤ)) =
        if j = 0 then (gapInteriorX P (2 * a) 0 : ℤ) else 0 := by
    intro j
    rw [← Finset.sum_mul, show Finset.Iic j = Finset.range (j + 1) from
        Finset.ext fun _ ↦ by simp,
      Int.alternating_sum_range_choose]
    split_ifs with hj <;> simp [hj]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr ha) h,
    gapInteriorX_zero]
  push_cast; rfl

/-- The set `A(N)` of units `u ∈ U(P)` such that `u + N ∈ U(P)`. -/
def nagellPairSet (P N : ℕ) [NeZero P] : Finset (ZMod P) :=
  (unitSet P).filter fun u ↦ u + (N : ZMod P) ∈ unitSet P

/-- Definitional unfolding of `nagellPairSet`. -/
theorem nagellPairSet_def (P N : ℕ) [NeZero P] :
    nagellPairSet P N = (unitSet P).filter fun u ↦ u + (N : ZMod P) ∈ unitSet P := by
  rfl

/-- Membership characterization for `nagellPairSet`. -/
@[simp]
theorem mem_nagellPairSet_iff {P N : ℕ} [NeZero P] {u : ZMod P} :
    u ∈ nagellPairSet P N ↔ u ∈ unitSet P ∧ u + (N : ZMod P) ∈ unitSet P := by
  simp [nagellPairSet_def]

/-- The set `B(N, i)` of units `u ∈ U(P)` with `u + N ∈ U(P)` having exactly `i` interior units
in `(u, u + N) mod P`. -/
def nagellPartSet (P N : ℕ) [NeZero P] (i : ℕ) : Finset (ZMod P) :=
  (unitSet P).filter fun u ↦
    u + (N : ZMod P) ∈ unitSet P ∧
      (unitSet P ∩ intIntervalMod P ((u.val : ℤ) + 1) ((u.val : ℤ) + (N : ℤ))).card = i

/-- Definitional unfolding of `nagellPartSet`. -/
theorem nagellPartSet_def (P N : ℕ) [NeZero P] (i : ℕ) :
    nagellPartSet P N i =
      (unitSet P).filter fun u ↦
        u + (N : ZMod P) ∈ unitSet P ∧
          (unitSet P ∩ intIntervalMod P ((u.val : ℤ) + 1) ((u.val : ℤ) + (N : ℤ))).card = i := by
  rfl

/-- Membership characterization for `nagellPartSet`. -/
@[simp]
theorem mem_nagellPartSet_iff {P N : ℕ} [NeZero P] {i : ℕ} {u : ZMod P} :
    u ∈ nagellPartSet P N i ↔
      u ∈ unitSet P ∧ u + (N : ZMod P) ∈ unitSet P ∧
        (unitSet P ∩ intIntervalMod P ((u.val : ℤ) + 1) ((u.val : ℤ) + (N : ℤ))).card = i := by
  simp [nagellPartSet_def]

/-- The cardinality of `nagellPairSet P N` equals Nagell's totient `Nat.nagellTotient (N : ℤ) P`.
-/
theorem card_nagellPairSet_eq_nagellTotient (P N : ℕ) [NeZero P] :
    (nagellPairSet P N).card = Nat.nagellTotient (N : ℤ) P := by
  rw [nagellTotient_eq_nu_pair, nu_def]
  congr 1; ext u; simp

private def interiorEvenUnits (P a : ℕ) [NeZero P] (u : ZMod P) : Finset ℕ :=
  (evenMid a).filter fun y ↦ u + (y : ZMod P) ∈ unitSet P

private theorem even_of_add_mem_unitSet {P : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    {u δ : ZMod P} (hu : u ∈ unitSet P) (huδ : u + δ ∈ unitSet P) : Even δ.val := by
  let f := ZMod.castHom hP2 (ZMod 2)
  have hfu : IsUnit (f u) := (mem_unitSet_iff.mp hu).map f
  have hfuδ : IsUnit (f u + f δ) := by rw [← map_add]; exact (mem_unitSet_iff.mp huδ).map f
  have hfδ : f δ = 0 :=
    (by decide : ∀ a b : ZMod 2, IsUnit a → IsUnit (a + b) → b = 0) (f u) (f δ) hfu hfuδ
  have hfδ' : (δ.val : ZMod 2) = 0 := by
    calc (δ.val : ZMod 2) = f (δ.val : ZMod P) := (map_natCast f δ.val).symm
      _ = f δ := by rw [ZMod.natCast_zmod_val]
      _ = 0 := hfδ
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff δ.val 2).mp hfδ')

private theorem interiorIntervalUnits_card_eq {P a : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    (h2aP : 2 * a < P) {u : ZMod P} (hu : u ∈ unitSet P) :
    (unitSet P ∩ intIntervalMod P ((u.val : ℤ) + 1) ((u.val : ℤ) + ((2 * a : ℕ) : ℤ))).card =
      (interiorEvenUnits P a u).card := by
  symm
  refine Finset.card_bij (fun y _ ↦ u + (y : ZMod P)) ?_ ?_ ?_
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyMid, hyU⟩
    rcases mem_evenMid_iff.mp hyMid with ⟨_, hy0, hy2a⟩
    refine Finset.mem_inter.mpr ⟨hyU, mem_intIntervalMod_iff.mpr
      ⟨(u.val : ℤ) + (y : ℤ), by omega, by omega, by push_cast; simp⟩⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have hval := congrArg ZMod.val (add_left_cancel heq)
    rwa [ZMod.val_natCast_of_lt (lt_trans (mem_evenMid_iff.mp (Finset.mem_filter.mp hy₁).1).2.2
        h2aP),
      ZMod.val_natCast_of_lt (lt_trans (mem_evenMid_iff.mp (Finset.mem_filter.mp hy₂).1).2.2
        h2aP)] at hval
  · intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwU, hwI⟩
    rcases mem_intIntervalMod_iff.mp hwI with ⟨k, hk1, hk2, rfl⟩
    let δ : ℕ := (k - (u.val : ℤ)).toNat
    have hδ2a : δ < 2 * a := by omega
    have hcast : (k : ZMod P) = u + (δ : ZMod P) := by
      rw [show k = (u.val : ℤ) + (δ : ℤ) by omega]; push_cast; simp
    have hδeven : Even δ := by
      have hev := even_of_add_mem_unitSet hP2 hu (hcast ▸ hwU)
      rwa [ZMod.val_natCast_of_lt (lt_trans hδ2a h2aP)] at hev
    exact ⟨δ, Finset.mem_filter.mpr ⟨mem_evenMid_iff.mpr ⟨hδeven, by omega, hδ2a⟩, hcast ▸ hwU⟩,
      hcast.symm⟩

private theorem mem_fwdConsecCore_gapInteriorConfig_iff {P a : ℕ} [NeZero P]
    (hP2 : 2 ∣ P) (h2aP : 2 * a < P) {Y : Finset ℕ} (hY : Y ⊆ evenMid a) (u : ZMod P) :
    u ∈ fwdConsecCore (gapInteriorConfig P (2 * a) Y) (unitSet P) ↔
      u ∈ nagellPairSet P (2 * a) ∧ interiorEvenUnits P a u = Y := by
  set T : Finset (ZMod P) := gapInteriorConfig P (2 * a) Y
  have hTlen : configLen T = 2 * a := configLen_gapInteriorConfig_eq h2aP hY
  constructor
  · intro hu
    rcases mem_fwdConsecCore_iff.mp hu with ⟨hucore, hufwd⟩
    rw [mem_configCore_iff] at hucore
    have huU : u ∈ unitSet P := by
      simpa using hucore 0 (mem_gapInteriorConfig_iff.mpr (Or.inr (Or.inl rfl)))
    have hu2a : u + ((2 * a : ℕ) : ZMod P) ∈ unitSet P :=
      hucore ((2 * a : ℕ) : ZMod P) (mem_gapInteriorConfig_iff.mpr (Or.inr (Or.inr rfl)))
    refine ⟨mem_nagellPairSet_iff.mpr ⟨huU, hu2a⟩, ?_⟩
    ext y; simp only [interiorEvenUnits, Finset.mem_filter]
    constructor
    · rintro ⟨hyMid, hyU⟩
      by_contra hyY
      have hy2a : y < 2 * a := (mem_evenMid_iff.mp hyMid).2.2
      have hcompl : (y : ZMod P) ∈ configCompl T := by
        rw [mem_configCompl_iff, hTlen, ZMod.val_natCast_of_lt (lt_trans hy2a h2aP)]
        exact ⟨not_mem_gapInteriorConfig_of_evenMid_sdiff h2aP hY hyMid hyY, hy2a⟩
      exact hufwd (y : ZMod P) hcompl hyU
    · intro hyY
      exact ⟨hY hyY, hucore (y : ZMod P) (mem_gapInteriorConfig_iff.mpr (Or.inl ⟨y, hyY, rfl⟩))⟩
  · rintro ⟨huPair, rfl⟩
    rcases mem_nagellPairSet_iff.mp huPair with ⟨huU, hu2a⟩
    rw [mem_fwdConsecCore_iff, mem_configCore_iff]
    refine ⟨fun t ht ↦ ?_, fun δ hδ hmem ↦ ?_⟩
    · rcases mem_gapInteriorConfig_iff.mp ht with ⟨y, hy, rfl⟩ | rfl | rfl
      · exact (Finset.mem_filter.mp hy).2
      · simpa using huU
      · exact hu2a
    · rcases mem_configCompl_iff.mp hδ with ⟨hδnotT, hδlt⟩
      rw [hTlen] at hδlt
      have hδ0 : 0 < δ.val := Nat.pos_of_ne_zero fun hv ↦ hδnotT
        (ZMod.val_injective P (hv.trans ZMod.val_zero.symm) ▸
          mem_gapInteriorConfig_iff.mpr (Or.inr (Or.inl rfl)))
      have hδin : δ.val ∈ interiorEvenUnits P a u :=
        Finset.mem_filter.mpr
          ⟨mem_evenMid_iff.mpr ⟨even_of_add_mem_unitSet hP2 huU hmem, hδ0, hδlt⟩,
            by simpa using hmem⟩
      exact hδnotT (mem_gapInteriorConfig_iff.mpr
        (Or.inl ⟨δ.val, hδin, ZMod.natCast_zmod_val δ⟩))

/-- Each partition piece `nagellPartSet P (2 * a) i` has cardinality `gapInteriorFwdM P (2 * a) i`.
-/
theorem card_nagellPartSet_eq_gapInteriorFwdM {P a : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    (h2aP : 2 * a < P) (i : ℕ) :
    (nagellPartSet P (2 * a) i).card = gapInteriorFwdM P (2 * a) i := by
  have hbi :
      nagellPartSet P (2 * a) i =
        ((evenMid a).powersetCard i).biUnion fun Y ↦
          fwdConsecCore (gapInteriorConfig P (2 * a) Y) (unitSet P) := by
    ext u
    rw [mem_nagellPartSet_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨huU, hu2a, hcard⟩
      have hcard' : (interiorEvenUnits P a u).card = i := by
        rw [← interiorIntervalUnits_card_eq hP2 h2aP huU]; simpa using hcard
      refine ⟨interiorEvenUnits P a u,
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hcard'⟩, ?_⟩
      exact (mem_fwdConsecCore_gapInteriorConfig_iff hP2 h2aP
        (Finset.filter_subset _ _) u).mpr ⟨mem_nagellPairSet_iff.mpr ⟨huU, hu2a⟩, rfl⟩
    · rintro ⟨Y, hY, hu⟩
      have hYsub := (Finset.mem_powersetCard.mp hY).1
      rcases (mem_fwdConsecCore_gapInteriorConfig_iff hP2 h2aP hYsub u).mp hu with ⟨huPair, hYeq⟩
      rcases mem_nagellPairSet_iff.mp huPair with ⟨huU, hu2a⟩
      refine ⟨huU, hu2a, ?_⟩
      rw [interiorIntervalUnits_card_eq hP2 h2aP huU, hYeq, (Finset.mem_powersetCard.mp hY).2]
  have hdisj :
      ((evenMid a).powersetCard i : Set (Finset ℕ)).PairwiseDisjoint
        (fun Y ↦ fwdConsecCore (gapInteriorConfig P (2 * a) Y) (unitSet P)) := by
    intro Y₁ hY₁ Y₂ hY₂ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    have h1 := ((mem_fwdConsecCore_gapInteriorConfig_iff hP2 h2aP
      (Finset.mem_powersetCard.mp hY₁).1 u).mp hu₁).2
    have h2 := ((mem_fwdConsecCore_gapInteriorConfig_iff hP2 h2aP
      (Finset.mem_powersetCard.mp hY₂).1 u).mp hu₂).2
    exact h1.symm.trans h2
  rw [hbi, Finset.card_biUnion hdisj, gapInteriorFwdM_def,
    Nat.mul_div_right a (by decide : 0 < 2)]
  simp_rw [fwdKappa_def]

/-- The sets `nagellPartSet P N i` for `i ∈ Finset.range a` are pairwise disjoint. -/
theorem nagellPartSet_pairwiseDisjoint (P N a : ℕ) [NeZero P] :
    (Finset.range a : Set ℕ).PairwiseDisjoint (nagellPartSet P N) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun u hui huj ↦ hij ?_
  exact (mem_nagellPartSet_iff.mp hui).2.2.symm.trans (mem_nagellPartSet_iff.mp huj).2.2

/-- The sets `nagellPartSet P (2 * a) i` for `0 ≤ i < a` partition `nagellPairSet P (2 * a)`. -/
theorem biUnion_nagellPartSet_eq_nagellPairSet {P a : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    (ha : 0 < a) (h2aP : 2 * a < P) :
    (Finset.range a).biUnion (nagellPartSet P (2 * a)) = nagellPairSet P (2 * a) := by
  ext u
  rw [Finset.mem_biUnion, mem_nagellPairSet_iff]
  constructor
  · rintro ⟨i, _, hui⟩; exact ⟨(mem_nagellPartSet_iff.mp hui).1, (mem_nagellPartSet_iff.mp hui).2.1⟩
  · rintro ⟨huU, hu2a⟩
    let k := (unitSet P ∩ intIntervalMod P ((u.val : ℤ) + 1)
      ((u.val : ℤ) + ((2 * a : ℕ) : ℤ))).card
    have hk_le : k ≤ a - 1 := by
      rw [show k = (interiorEvenUnits P a u).card from interiorIntervalUnits_card_eq hP2 h2aP huU,
        ← card_evenMid a]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact ⟨k, Finset.mem_range.mpr (by omega), mem_nagellPartSet_iff.mpr ⟨huU, hu2a, rfl⟩⟩

/-- Under the Jacobsthal bound `2 * a + Nat.jacobsthal P < P`, `(nagellPartSet P (2 * a) i).card`
equals `gapInteriorM P (2 * a) i`. -/
theorem card_nagellPartSet_eq_gapInteriorM_of_jacobsthal {P a : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    (hL : 2 * a + Nat.jacobsthal P < P) (i : ℕ) :
    (nagellPartSet P (2 * a) i).card = gapInteriorM P (2 * a) i := by
  have hjac_pos : 0 < Nat.jacobsthal P := Nat.jacobsthal_pos (NeZero.pos P)
  rw [gapInteriorM_eq_gapInteriorFwdM_of_jacobsthal hL]
  exact card_nagellPartSet_eq_gapInteriorFwdM hP2 (by omega) i

private theorem nagellPartSet_two_zero_card : (nagellPartSet 2 2 0).card = 1 := by
  have hu2 : unitSet 2 = ({1} : Finset (ZMod 2)) := by rw [unitSet_def]; decide
  rw [nagellPartSet_def, hu2]
  have helem :
      ∀ u ∈ ({1} : Finset (ZMod 2)),
        u + ((2 : ℕ) : ZMod 2) ∈ ({1} : Finset (ZMod 2)) ∧
          (({1} : Finset (ZMod 2)) ∩
            intIntervalMod 2 ((u.val : ℤ) + 1) ((u.val : ℤ) + ((2 : ℕ) : ℤ))).card = 0 := by
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    refine ⟨by decide, ?_⟩
    rw [intIntervalMod_def]
    decide
  rw [Finset.filter_true_of_mem helem, Finset.card_singleton]

private theorem nagellPartSet_two_ne_zero_card {i : ℕ} (hi0 : i ≠ 0) :
    (nagellPartSet 2 2 i).card = 0 := by
  have hu2 : unitSet 2 = ({1} : Finset (ZMod 2)) := by rw [unitSet_def]; decide
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  have hu' := mem_nagellPartSet_iff.mp hu
  have hu1 : u = 1 := Finset.mem_singleton.mp (hu2 ▸ hu'.1)
  subst hu1
  have h1val : (1 : ZMod 2).val = 1 := by decide
  have hem : unitSet 2 ∩ intIntervalMod 2 ((1 : ZMod 2).val + 1)
      ((1 : ZMod 2).val + ((2 : ℕ) : ℤ)) = ∅ := by
    rw [hu2, intIntervalMod_def, h1val]; decide
  rw [hem, Finset.card_empty] at hu'
  exact hi0 hu'.2.2.symm

/-- In the primorial regime `P = primorial p` (`p.Prime`, `0 < a < p`),
`(nagellPartSet P (2 * a) i).card` equals `gapInteriorM P (2 * a) i`. -/
theorem card_nagellPartSet_eq_gapInteriorM_primorial {p P a : ℕ} [NeZero P]
    (hp : p.Prime) (hP : P = primorial p) (ha : 0 < a) (hap : a < p) (i : ℕ) :
    (nagellPartSet P (2 * a) i).card = gapInteriorM P (2 * a) i := by
  by_cases hp2 : p = 2
  · subst hp2
    have ha1 : a = 1 := by omega
    have hP2' : P = 2 := hP.trans (by decide)
    subst ha1 hP2'
    rw [show 2 * 1 = 2 from rfl, gapInteriorM_eq_gapInteriorFwdM_two i]
    by_cases hi0 : i = 0
    · subst hi0
      rw [nagellPartSet_two_zero_card, gapInteriorFwdM_two_zero]
    · have hR : gapInteriorFwdM 2 2 i = 0 := by
        rw [gapInteriorFwdM_def, show 2 / 2 = 1 from rfl,
          Finset.powersetCard_eq_empty.mpr (by rw [card_evenMid]; omega), Finset.sum_empty]
      rw [nagellPartSet_two_ne_zero_card hi0, hR]
  · subst hP
    rw [gapInteriorM_eq_gapInteriorFwdM_primorial hp rfl ha hap]
    exact card_nagellPartSet_eq_gapInteriorFwdM
      (Nat.prime_two.dvd_primorial_iff.mpr hp.two_le) (two_mul_lt_primorial_of_ne_two hp hp2 hap) i

/-- Partition proof of `eq:sum_M` for `gapInteriorFwdM` (`2 ∣ P`, `0 < a`, `2 * a < P`). -/
theorem sum_gapInteriorFwdM_eq_nagellTotient {P a : ℕ} [NeZero P] (hP2 : 2 ∣ P)
    (ha : 0 < a) (h2aP : 2 * a < P) :
    ∑ i ∈ Finset.range a, gapInteriorFwdM P (2 * a) i = Nat.nagellTotient (2 * a) P := by
  calc
    ∑ i ∈ Finset.range a, gapInteriorFwdM P (2 * a) i
        = ∑ i ∈ Finset.range a, (nagellPartSet P (2 * a) i).card :=
          Finset.sum_congr rfl fun i _ ↦ (card_nagellPartSet_eq_gapInteriorFwdM hP2 h2aP i).symm
    _ = ((Finset.range a).biUnion (nagellPartSet P (2 * a))).card :=
          (Finset.card_biUnion (nagellPartSet_pairwiseDisjoint P (2 * a) a)).symm
    _ = (nagellPairSet P (2 * a)).card := by
          rw [biUnion_nagellPartSet_eq_nagellPairSet hP2 ha h2aP]
    _ = Nat.nagellTotient (2 * a) P := by
          rw [card_nagellPairSet_eq_nagellTotient]; push_cast; rfl

/-- Repaired `eq:sum_M` under the complementary-arc condition. -/
theorem sum_gapInteriorM_eq_nagellTotient_of_complementary_arc {P a : ℕ} [NeZero P]
    (hP2 : 2 ∣ P) (ha : 0 < a) (h2aP : 2 * a < P)
    (harc : ∀ Y ⊆ evenMid a,
      ∀ x ∈ consecCore (gapInteriorConfig P (2 * a) Y) (unitSet P),
        ∃ w ∈ unitSet P, 2 * a < (w - x).val) :
    ∑ i ∈ Finset.range a, gapInteriorM P (2 * a) i = Nat.nagellTotient (2 * a) P := by
  calc
    ∑ i ∈ Finset.range a, gapInteriorM P (2 * a) i
        = ∑ i ∈ Finset.range a, gapInteriorFwdM P (2 * a) i :=
          Finset.sum_congr rfl fun i _ ↦ gapInteriorM_eq_gapInteriorFwdM_of_complementary_arc h2aP
            fun Y hY ↦ harc Y (Finset.mem_powersetCard.mp hY).1
    _ = Nat.nagellTotient (2 * a) P := sum_gapInteriorFwdM_eq_nagellTotient hP2 ha h2aP

/-- Repaired `eq:sum_M` under the Jacobsthal bound `2 * a + Nat.jacobsthal P < P`. -/
theorem sum_gapInteriorM_eq_nagellTotient_of_jacobsthal {P a : ℕ} [NeZero P]
    (hP2 : 2 ∣ P) (ha : 0 < a) (hL : 2 * a + Nat.jacobsthal P < P) :
    ∑ i ∈ Finset.range a, gapInteriorM P (2 * a) i = Nat.nagellTotient (2 * a) P := by
  have hjac_pos : 0 < Nat.jacobsthal P := Nat.jacobsthal_pos (NeZero.pos P)
  exact sum_gapInteriorM_eq_nagellTotient_of_complementary_arc hP2 ha (by omega)
    fun _ _ x _ ↦ exists_unit_in_complementary_arc_of_jacobsthal hL x

/-- Repaired `eq:sum_M` in the primorial regime `P = primorial p` for all primes `p` and
`0 < a < p`. -/
theorem sum_gapInteriorM_primorial_eq_nagellTotient {p P a : ℕ} [NeZero P]
    (hp : p.Prime) (hP : P = primorial p) (ha : 0 < a) (hap : a < p) :
    ∑ i ∈ Finset.range a, gapInteriorM P (2 * a) i = Nat.nagellTotient (2 * a) P := by
  by_cases hp2 : p = 2
  · subst hp2
    have ha1 : a = 1 := by omega
    have hP2' : P = 2 := hP.trans (by decide)
    subst ha1 hP2'
    rw [Finset.range_one, Finset.sum_singleton, show (2 * 1 : ℕ) = 2 from rfl,
      gapInteriorM_eq_gapInteriorFwdM_two 0, gapInteriorFwdM_two_zero,
      show (2 : ℤ) * ((1 : ℕ) : ℤ) = (2 : ℤ) from rfl]
    exact ((Nat.nagellTotient_prime 2 Nat.prime_two).trans (by decide)).symm
  · subst hP
    rw [Finset.sum_congr rfl fun i _ ↦ gapInteriorM_eq_gapInteriorFwdM_primorial hp rfl ha hap]
    exact sum_gapInteriorFwdM_eq_nagellTotient
      (Nat.prime_two.dvd_primorial_iff.mpr hp.two_le) ha
      (two_mul_lt_primorial_of_ne_two hp hp2 hap)

/-! ### Case-2 counterexamples, disproofs, non-vacuity witness, and `K(90, 43#) > 0` -/

private theorem gapInteriorM_thirty_twentyfour_zero :
    gapInteriorM 30 (2 * 12) 0 = 2 ∧ gapInteriorFwdM 30 (2 * 12) 0 = 0 := by
  rcases thm_cccf_counterexample_thirty with ⟨_, _, _, _, _, hkappa, hfwd, _⟩
  have hcfg : gapInteriorConfig 30 (2 * 12) ∅ = ({0, (24 : ZMod 30)} : Finset (ZMod 30)) := by
    ext z; simp
  rw [gapInteriorM_def, gapInteriorFwdM_def, show 2 * 12 / 2 = 12 from rfl,
    Finset.powersetCard_zero, Finset.sum_singleton, Finset.sum_singleton, hcfg]
  exact ⟨hkappa, hfwd⟩

/-- Counterexample to the unconditioned statement of `lem:rel_M_X` (`eq:rel_M_X`) at
`p = 5`, `P = 30 = primorial 5`, `a = 12`, and `i = 0`. -/
theorem lem_rel_M_X_counterexample :
    Nat.Prime 5 ∧ primorial 5 = 30 ∧ 0 < (12 : ℕ) ∧ (0 : ℕ) < 12 ∧ 2 * (12 : ℕ) < 30 ∧
      gapInteriorM 30 (2 * 12) 0 = 2 ∧
      (∑ k ∈ Finset.Iic (12 - 1 - 0),
        (-1 : ℤ) ^ k * ((0 + k).choose k : ℤ) * (gapInteriorX 30 (2 * 12) (0 + k) : ℤ)) = 0 ∧
      (gapInteriorM 30 (2 * 12) 0 : ℤ) ≠
        ∑ k ∈ Finset.Iic (12 - 1 - 0),
          (-1 : ℤ) ^ k * ((0 + k).choose k : ℤ) * (gapInteriorX 30 (2 * 12) (0 + k) : ℤ) := by
  rcases gapInteriorM_thirty_twentyfour_zero with ⟨hM, hfwd⟩
  have hrhs :
      (∑ k ∈ Finset.Iic (12 - 1 - 0),
        (-1 : ℤ) ^ k * ((0 + k).choose k : ℤ) * (gapInteriorX 30 (2 * 12) (0 + k) : ℤ)) = 0 := by
    rw [← gapInteriorFwdM_eq_rel_sum (by decide : 2 ∣ 30) (by omega : 2 * 12 < 30) 0, hfwd,
      Nat.cast_zero]
  refine ⟨by decide, by decide, by omega, by omega, by omega, hM, hrhs, ?_⟩
  rw [hM, hrhs]; decide

/-- Disproof of the unconditioned statement of `lem:rel_M_X` (`eq:rel_M_X`), even restricted to
primorials `P = primorial p` and `2 * a < P`. -/
theorem lem_rel_M_X_unconditional_false :
    ¬ ∀ (p a i : ℕ), p.Prime → 0 < a → 2 * a < primorial p → i < a →
      (gapInteriorM (primorial p) (2 * a) i : ℤ) =
        ∑ k ∈ Finset.Iic (a - 1 - i),
          (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) *
            (gapInteriorX (primorial p) (2 * a) (i + k) : ℤ) := by
  intro h
  rcases lem_rel_M_X_counterexample with ⟨hp5, hprim5, ha12, hi0, h24, _, _, hne⟩
  have h5 := h 5 12 0 hp5 ha12 (hprim5.symm ▸ h24) hi0
  simp only [hprim5] at h5
  exact hne h5

/-- Counterexample to the unconditioned statement of `thm:formula_MNi` (`eq:formula_MNi`) at
`p = 5`, `P = 30 = primorial 5`, `a = 12`, and `i = 0`. -/
theorem thm_formula_MNi_counterexample :
    Nat.Prime 5 ∧ primorial 5 = 30 ∧ 0 < (12 : ℕ) ∧ (0 : ℕ) < 12 ∧ 2 * (12 : ℕ) < 30 ∧
      gapInteriorM 30 (2 * 12) 0 = 2 ∧
      (∑ k ∈ Finset.Iic (12 - 1 - 0),
        (-1 : ℤ) ^ k * ((0 + k).choose k : ℤ) *
          ∑ Y ∈ (evenMid 12).powersetCard (0 + k),
            ∏ q ∈ (30 : ℕ).primeFactors,
              ((q : ℤ) - ((configModDivisor q (gapInteriorConfig 30 (2 * 12) Y)).card : ℤ))) = 0 ∧
      (gapInteriorM 30 (2 * 12) 0 : ℤ) ≠
        ∑ k ∈ Finset.Iic (12 - 1 - 0),
          (-1 : ℤ) ^ k * ((0 + k).choose k : ℤ) *
            ∑ Y ∈ (evenMid 12).powersetCard (0 + k),
              ∏ q ∈ (30 : ℕ).primeFactors,
                ((q : ℤ) -
                  ((configModDivisor q (gapInteriorConfig 30 (2 * 12) Y)).card : ℤ)) := by
  rcases gapInteriorM_thirty_twentyfour_zero with ⟨hM, hfwd⟩
  have hsq : Squarefree (30 : ℕ) := Nat.primorialProd_three ▸ Nat.squarefree_primorialProd 3
  have hrhs :
      (∑ k ∈ Finset.Iic (12 - 1 - 0),
        (-1 : ℤ) ^ k * ((0 + k).choose k : ℤ) *
          ∑ Y ∈ (evenMid 12).powersetCard (0 + k),
            ∏ q ∈ (30 : ℕ).primeFactors,
              ((q : ℤ) -
                ((configModDivisor q (gapInteriorConfig 30 (2 * 12) Y)).card : ℤ))) = 0 := by
    rw [← gapInteriorFwdM_eq_sum_prod hsq (by decide : 2 ∣ 30) (by omega : 2 * 12 < 30) 0, hfwd,
      Nat.cast_zero]
  refine ⟨by decide, by decide, by omega, by omega, by omega, hM, hrhs, ?_⟩
  rw [hM, hrhs]; decide

/-- Disproof of the unconditioned statement of `thm:formula_MNi` (`eq:formula_MNi`), even
restricted to primorials `P = primorial p` and `2 * a < P`. -/
theorem thm_formula_MNi_unconditional_false :
    ¬ ∀ (p a i : ℕ), p.Prime → 0 < a → 2 * a < primorial p → i < a →
      (gapInteriorM (primorial p) (2 * a) i : ℤ) =
        ∑ k ∈ Finset.Iic (a - 1 - i),
          (-1 : ℤ) ^ k * ((i + k).choose k : ℤ) *
            ∑ Y ∈ (evenMid a).powersetCard (i + k),
              ∏ q ∈ (primorial p).primeFactors,
                ((q : ℤ) -
                  ((configModDivisor q (gapInteriorConfig (primorial p) (2 * a) Y)).card : ℤ)) := by
  intro h
  rcases thm_formula_MNi_counterexample with ⟨hp5, hprim5, ha12, hi0, h24, _, _, hne⟩
  have h5 := h 5 12 0 hp5 ha12 (hprim5.symm ▸ h24) hi0
  simp only [hprim5] at h5
  exact hne h5

/-- Counterexample to the unconditioned statement of `eq:sum_M` (`a < p` omitted) at `p = 5`,
`P = 30 = primorial 5`, `a = 12` (`N = 24`): `Nat.nagellTotient 24 30 < ∑ i, gapInteriorM 30 24 i`,
verified directly via `fwdKappa_le_kappa` and `thm_cccf_counterexample_thirty`. -/
theorem eq_sum_M_counterexample :
    Nat.Prime 5 ∧ primorial 5 = 30 ∧ 0 < (12 : ℕ) ∧ 2 * (12 : ℕ) < 30 ∧
      Nat.nagellTotient 24 30 < ∑ i ∈ Finset.range 12, gapInteriorM 30 (2 * 12) i ∧
      ∑ i ∈ Finset.range 12, gapInteriorM 30 (2 * 12) i ≠ Nat.nagellTotient 24 30 := by
  rcases gapInteriorM_thirty_twentyfour_zero with ⟨hM, hfwd⟩
  have hsum_fwd :
      ∑ i ∈ Finset.range 12, gapInteriorFwdM 30 (2 * 12) i = Nat.nagellTotient 24 30 := by
    simpa using sum_gapInteriorFwdM_eq_nagellTotient (by decide : 2 ∣ 30) (by omega : 0 < 12)
      (by omega : 2 * 12 < 30)
  have hlt : Nat.nagellTotient 24 30 < ∑ i ∈ Finset.range 12, gapInteriorM 30 (2 * 12) i := by
    rw [← hsum_fwd]
    exact Finset.sum_lt_sum (fun i _ ↦ gapInteriorFwdM_le_gapInteriorM 30 (2 * 12) i)
      ⟨0, Finset.mem_range.mpr (by omega), by omega⟩
  exact ⟨by decide, by decide, by omega, by omega, hlt, hlt.ne'⟩

/-- Disproof of the unconditioned statement of `eq:sum_M` without `a < p`, even with
`2 * a < primorial p`. -/
theorem eq_sum_M_unconditional_false :
    ¬ ∀ (p a : ℕ), p.Prime → 0 < a → 2 * a < primorial p →
      ∑ i ∈ Finset.range a, gapInteriorM (primorial p) (2 * a) i =
        Nat.nagellTotient (2 * a) (primorial p) := by
  intro h
  rcases eq_sum_M_counterexample with ⟨hp5, hprim5, ha12, h24, _, hne⟩
  have h5 := h 5 12 hp5 ha12 (hprim5.symm ▸ h24)
  simp only [hprim5] at h5
  exact hne h5

/-- Unconditional non-degenerate witness for Section 5 at `p = 5`, `P = 30`, `a = 3`, `N = 6`:
checks `gapInteriorX`, `gapInteriorM`, `eq:sum_M`, and `nagellPartSet` cardinalities. -/
theorem interiorGaps_witness :
    Nat.Prime 5 ∧ primorial 5 = 30 ∧ 0 < (3 : ℕ) ∧ (3 : ℕ) < 5 ∧
      gapInteriorX 30 6 0 = 6 ∧ gapInteriorX 30 6 1 = 4 ∧ gapInteriorX 30 6 2 = 0 ∧
      gapInteriorM 30 6 0 = 2 ∧ gapInteriorM 30 6 1 = 4 ∧ gapInteriorM 30 6 2 = 0 ∧
      ∑ i ∈ Finset.range 3, gapInteriorM 30 6 i = Nat.nagellTotient 6 30 ∧
      (nagellPartSet 30 6 0).card = 2 ∧
      (nagellPartSet 30 6 1).card = 4 ∧
      (nagellPartSet 30 6 2).card = 0 := by
  have hp5 : Nat.Prime 5 := by decide
  have hprim5 : primorial 5 = 30 := by decide
  have hL30 : 2 * 3 + Nat.jacobsthal 30 < 30 := by rw [Nat.jacobsthal_thirty]; omega
  have he3 : evenMid 3 = {2, 4} := by rw [evenMid_def]; decide
  have hpc0 : ({2, 4} : Finset ℕ).powersetCard 0 = {∅} := by decide
  have hpc1 : ({2, 4} : Finset ℕ).powersetCard 1 = {{2}, {4}} := by decide
  have hpc2 : ({2, 4} : Finset ℕ).powersetCard 2 = {{2, 4}} := by decide
  have hcfg0 : gapInteriorConfig 30 6 ∅ = ({0, 6} : Finset (ZMod 30)) := by decide
  have hcfg2 : gapInteriorConfig 30 6 {2} = ({0, 2, 6} : Finset (ZMod 30)) := by decide
  have hcfg4 : gapInteriorConfig 30 6 {4} = ({0, 4, 6} : Finset (ZMod 30)) := by decide
  have hcfg24 : gapInteriorConfig 30 6 {2, 4} = ({0, 2, 4, 6} : Finset (ZMod 30)) := by decide
  have hc0 : configCore ({0, 6} : Finset (ZMod 30)) (unitSet 30) = {1, 7, 11, 13, 17, 23} := by
    rw [configCore_def, unitSet_thirty]; decide
  have hc2 : configCore ({0, 2, 6} : Finset (ZMod 30)) (unitSet 30) = {11, 17} := by
    rw [configCore_def, unitSet_thirty]; decide
  have hc4 : configCore ({0, 4, 6} : Finset (ZMod 30)) (unitSet 30) = {7, 13} := by
    rw [configCore_def, unitSet_thirty]; decide
  have hc24 : configCore ({0, 2, 4, 6} : Finset (ZMod 30)) (unitSet 30) = ∅ := by
    rw [configCore_def, unitSet_thirty]; decide
  have hx0 : gapInteriorX 30 6 0 = 6 := by
    rw [gapInteriorX_def, show 6 / 2 = 3 from rfl, he3, hpc0, Finset.sum_singleton, hcfg0,
      nu_def, hc0]
    decide
  have hx1 : gapInteriorX 30 6 1 = 4 := by
    rw [gapInteriorX_def, show 6 / 2 = 3 from rfl, he3, hpc1, Finset.sum_pair (by decide),
      hcfg2, hcfg4, nu_def, nu_def, hc2, hc4]
    decide
  have hx2 : gapInteriorX 30 6 2 = 0 := by
    rw [gapInteriorX_def, show 6 / 2 = 3 from rfl, he3, hpc2, Finset.sum_singleton, hcfg24,
      nu_def, hc24]
    decide
  have hM_eq : ∀ i, gapInteriorM 30 6 i = gapInteriorFwdM 30 6 i := fun i ↦
    gapInteriorM_eq_gapInteriorFwdM_of_jacobsthal (P := 30) (a := 3) (i := i) hL30
  have hf0 : fwdKappa ({0, 6} : Finset (ZMod 30)) (unitSet 30) = 2 := by
    rw [fwdKappa_def, fwdConsecCore_def, hc0, configCompl_def, configLen_def, unitSet_thirty]
    decide
  have hf2 : fwdKappa ({0, 2, 6} : Finset (ZMod 30)) (unitSet 30) = 2 := by
    rw [fwdKappa_def, fwdConsecCore_def, hc2, configCompl_def, configLen_def, unitSet_thirty]
    decide
  have hf4 : fwdKappa ({0, 4, 6} : Finset (ZMod 30)) (unitSet 30) = 2 := by
    rw [fwdKappa_def, fwdConsecCore_def, hc4, configCompl_def, configLen_def, unitSet_thirty]
    decide
  have hf24 : fwdKappa ({0, 2, 4, 6} : Finset (ZMod 30)) (unitSet 30) = 0 := by
    rw [fwdKappa_def, fwdConsecCore_def, hc24, Finset.filter_empty, Finset.card_empty]
  have hm0 : gapInteriorM 30 6 0 = 2 := by
    rw [hM_eq 0, gapInteriorFwdM_def, show 6 / 2 = 3 from rfl, he3, hpc0, Finset.sum_singleton,
      hcfg0, hf0]
  have hm1 : gapInteriorM 30 6 1 = 4 := by
    rw [hM_eq 1, gapInteriorFwdM_def, show 6 / 2 = 3 from rfl, he3, hpc1,
      Finset.sum_pair (by decide), hcfg2, hcfg4, hf2, hf4]
  have hm2 : gapInteriorM 30 6 2 = 0 := by
    rw [hM_eq 2, gapInteriorFwdM_def, show 6 / 2 = 3 from rfl, he3, hpc2, Finset.sum_singleton,
      hcfg24, hf24]
  have hsum : ∑ i ∈ Finset.range 3, gapInteriorM 30 6 i = Nat.nagellTotient 6 30 := by
    simpa using sum_gapInteriorM_eq_nagellTotient_of_jacobsthal (P := 30) (a := 3)
      (by decide : 2 ∣ 30) (by omega : 0 < 3) hL30
  have hb : ∀ i val, gapInteriorM 30 6 i = val → (nagellPartSet 30 6 i).card = val := by
    intro i val hm
    have hcard := card_nagellPartSet_eq_gapInteriorM_of_jacobsthal (P := 30) (a := 3)
      (by decide : 2 ∣ 30) hL30 i
    simpa only [show 2 * 3 = 6 from rfl, hm] using hcard
  exact ⟨hp5, hprim5, by omega, by omega, hx0, hx1, hx2, hm0, hm1, hm2, hsum,
    hb 0 2 hm0, hb 1 4 hm1, hb 2 0 hm2⟩

/-- For `p = 43`, the primorial gap count `gapCountK 90 (primorial 43)` is strictly positive
(`NCONS_NNTDM.tex:663`, OEIS A048670), proved from `arithGapCount_90_primorial_43_pos` and
`Nat.jacobsthal_le_two_pow_cardDistinctFactors`. -/
theorem gapCountK_90_primorial_43_pos : 0 < gapCountK 90 (primorial 43) := by
  have homega : ArithmeticFunction.cardDistinctFactors (primorial 43) = 14 := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, primeFactors_primorial_eq]
    decide
  have hjac : Nat.jacobsthal (primorial 43) ≤ 2 ^ 14 := by
    rw [← homega]; exact Nat.jacobsthal_le_two_pow_cardDistinctFactors (primorial_pos 43)
  have hL : 90 + Nat.jacobsthal (primorial 43) < primorial 43 := by
    rw [primorial_forty_three] at hjac ⊢; omega
  have h90 : 90 < primorial 43 := by omega
  set T : Finset (ZMod (primorial 43)) := {0, ((90 : ℕ) : ZMod (primorial 43))}
  have hT : IsConfiguration T := isConfiguration_iff.mpr (Finset.mem_insert_self _ _)
  have heq : gapCountK 90 (primorial 43) = arithGapCount 90 (primorial 43) := by
    rw [gapCountK_def, arithGapCount_eq_fwdKappa h90, kappa_def, fwdKappa_def,
      consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal hT ((configLen_pair_zero h90).symm ▸ hL)]
  rw [heq]
  exact arithGapCount_90_primorial_43_pos

end

end Papers.arxiv_2311_06873
