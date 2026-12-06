module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex E. Kossovsky, Wayne M. Lawton, "A
   Mathematical Analysis of Benford's Law and its Generalization", arXiv:2308.07773 (v1),
   https://arxiv.org/abs/2308.07773. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07773.GeneralLaw

/-!
# Kossovsky's Partition and George Andrews' Limit Theorem

Formalization of Appendix 1 of Kossovsky and Lawton (`arXiv:2308.07773v1`) under standard Lean
axioms: Kossovsky's truncated, shifted, and scaled partitions of $(0, \infty)$, the base-$(D + 1)$
scaled first-digit characterization, the reciprocal-density probability measure on $[w, L]$, and
George Andrews' limit theorem for the generalized rank probabilities.

## Source correspondence (`Benf_11_Aug.tex`, arXiv:2308.07773v1)
- Appendix 1, Equation (37) (lines 832--834): `kossovskyTruncatedPartition_eq_Ioi`,
  `kossovskyTruncatedPartition_disjoint_Ioo`, `kossovskyTruncatedPartition_pairwiseDisjoint`.
- Appendix 1, Equation (38) (lines 836--841): `existsUnique_zpow_mul_Ico_of_pos`,
  `kossovskyShiftedPartition_eq_Ioi`.
- Appendix 1, Equation (39) and base-$(D+1)$ remark (lines 845--850):
  `kossovskyScaledPartition_eq_Ioi`, `mem_const_mul_sigmaFD_iff_rankFD_div`,
  `mem_const_mul_sigmaFD_add_one_iff`.
- Appendix 1, Equation (40) (lines 856--861): `reciprocalMeasure`,
  `isProbabilityMeasure_reciprocalMeasure`, `reciprocalRankProb`,
  `tendsto_reciprocalRankProb_atTop`.
-/

public section

namespace Papers.arxiv_2308_07773

open MeasureTheory Filter Topology Finset ProbabilityTheory Real
open PaperLib.Real PaperLib.ProbabilityTheory

/-! ### Appendix 1: Kossovsky's Truncated, Shifted, and Scaled Partitions -/

private noncomputable def kpNode (F : ℝ) (D k : ℕ) : ℝ := 1 + (k : ℝ) * (F - 1) / (D : ℝ)

private lemma kpNode_self {F : ℝ} {D : ℕ} (hD : 1 ≤ D) : kpNode F D D = F := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold kpNode; rw [mul_div_cancel_left₀ _ hD0]; ring

private lemma kpNode_sub_one {F : ℝ} {D d : ℕ} (hd : 1 ≤ d) :
    kpNode F D (d - 1) = 1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ) := by
  simp [kpNode, Nat.cast_sub hd]

private lemma one_le_kpNode {F : ℝ} (hF : 1 ≤ F) (D k : ℕ) : 1 ≤ kpNode F D k := by
  unfold kpNode
  linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hF)) (Nat.cast_nonneg D)]

private lemma kpNode_strictMono {F : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) :
    StrictMono (kpNode F D) := fun _ _ hij ↦ by
  unfold kpNode; have := Nat.cast_pos (α := ℝ).mpr hD; have := sub_pos.mpr hF; gcongr

private lemma kpNode_le_base {F : ℝ} {D k : ℕ} (hF : 1 < F) (hD : 1 ≤ D) (hk : k ≤ D) :
    kpNode F D k ≤ F :=
  ((kpNode_strictMono hF hD).monotone hk).trans_eq (kpNode_self hD)

private lemma mantissaBin_eq_kpNode {F : ℝ} {D d : ℕ} (hd : 1 ≤ d) :
    mantissaBin F D d = Set.Ico (kpNode F D (d - 1)) (kpNode F D d) := by
  rw [mantissaBin_def, kpNode_sub_one hd, kpNode]

private lemma glorqProb_eq_logb_kpNode_div {F : ℝ} {D d : ℕ} (hd : 1 ≤ d) :
    glorqProb F D d = logb F (kpNode F D d / kpNode F D (d - 1)) := by
  rw [glorqProb_def, kpNode_sub_one hd, kpNode]

/-- Kossovsky's truncated partition of $(0, \infty)$ above $w > 0$. -/
theorem kossovskyTruncatedPartition_eq_Ioi {F w : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D)
    (hw : 0 < w) : Set.Ioo 0 w ∪
      (⋃ d ∈ Icc 1 D, ⋃ j : ℕ, (fun u : ℝ ↦ u * w * F ^ j) '' mantissaBin F D d) = Set.Ioi 0 := by
  have hF0 : 0 < F := zero_lt_one.trans hF
  ext x; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_iUnion, Set.mem_image, Set.mem_Ioi]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (⟨hx, _⟩ | ⟨d, hd, j, u, hu, rfl⟩)
    · exact hx
    · have : 1 ≤ u := (mantissaBin_subset_Ico hF hd hu).1; positivity
  · rcases lt_or_ge x w with hlt | hge
    · exact Or.inl ⟨hx, hlt⟩
    · right; have hxw : 1 ≤ x / w := (one_le_div hw).mpr hge
      have hxw0 : 0 < x / w := zero_lt_one.trans_le hxw
      refine ⟨rankFD F D (x / w), rankFD_mem_Icc hF hD hxw0, ⌊logb F (x / w)⌋.toNat,
        mantissa F (x / w), (mem_sigmaFD_iff_mantissa hF hxw0 (rankFD_mem_Icc hF hD hxw0)).mp
          (mem_sigmaFD_rankFD hF hD hxw0), ?_⟩
      rw [show F ^ (⌊logb F (x / w)⌋.toNat : ℕ) = F ^ ⌊logb F (x / w)⌋ by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (logb_nonneg hF hxw))],
        mul_right_comm, mantissa_mul_zpow_floor_logb hF hxw0, div_mul_cancel₀ x hw.ne']

/-- For $F > 1$, $w > 0$, $d \in \{1, \dots, D\}$, and $j \in \mathbb{N}$, $(0, w)$ is disjoint from
each scaled mantissa bin `[1 + (d - 1)(F - 1)/D, 1 + d(F - 1)/D) w F^j`. -/
theorem kossovskyTruncatedPartition_disjoint_Ioo {F w : ℝ} {D d : ℕ} (hF : 1 < F) (hw : 0 < w)
    (hd : d ∈ Icc 1 D) (j : ℕ) :
    Disjoint (Set.Ioo 0 w) ((fun u : ℝ ↦ u * w * F ^ j) '' mantissaBin F D d) := by
  refine Set.disjoint_left.mpr fun x hx hmem ↦ ?_
  rcases hmem with ⟨u, hu, rfl⟩
  have hu1 : 1 ≤ u := (mantissaBin_subset_Ico hF hd hu).1
  have hFj : (1 : ℝ) ≤ F ^ j := one_le_pow₀ hF.le
  have hw_le : w ≤ u * w * F ^ j := by
    calc w = 1 * w * 1 := by ring
      _ ≤ u * w * F ^ j := mul_le_mul (mul_le_mul_of_nonneg_right hu1 hw.le) hFj zero_le_one
          (mul_nonneg (zero_le_one.trans hu1) hw.le)
  exact not_lt_of_ge hw_le hx.2

/-- The pieces `[1 + (d - 1)(F - 1)/D, 1 + d(F - 1)/D) w F^j` for $d \in \{1, \dots, D\}$ and
$j \in \mathbb{N}$ are pairwise disjoint. -/
theorem kossovskyTruncatedPartition_pairwiseDisjoint {F w : ℝ} {D : ℕ} (hF : 1 < F) (hw : 0 < w) :
    Set.PairwiseDisjoint ((↑(Icc 1 D) : Set ℕ) ×ˢ (Set.univ : Set ℕ))
      (fun p : ℕ × ℕ ↦ (fun u : ℝ ↦ u * w * F ^ p.2) '' mantissaBin F D p.1) := by
  rintro ⟨d₁, j₁⟩ ⟨hd₁, _⟩ ⟨d₂, j₂⟩ ⟨hd₂, _⟩ hne
  rw [Function.onFun, Set.disjoint_iff]
  rintro x ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hEq⟩⟩
  have hu₁' : u₁ ∈ Set.Ico 1 F := mantissaBin_subset_Ico hF hd₁ hu₁
  have hu₂' : u₂ ∈ Set.Ico 1 F := mantissaBin_subset_Ico hF hd₂ hu₂
  have hmul : u₂ * F ^ (j₂ : ℤ) = u₁ * F ^ (j₁ : ℤ) := by
    have hEq' : u₂ * F ^ j₂ * w = u₁ * F ^ j₁ * w := by linarith
    have hdiv := mul_right_cancel₀ hw.ne' hEq'
    simpa [zpow_natCast] using hdiv
  have hypos : 0 < u₁ * F ^ (j₁ : ℤ) :=
    mul_pos (zero_lt_one.trans_le hu₁'.1) (zpow_pos (zero_lt_one.trans hF) j₁)
  have huniq := (existsUnique_mantissa_mul_zpow hF hypos).unique
    (y₁ := (u₂, (j₂ : ℤ))) (y₂ := (u₁, (j₁ : ℤ)))
    ⟨hu₂', hmul.symm⟩ ⟨hu₁', rfl⟩
  have hu_eq : u₂ = u₁ := congrArg Prod.fst huniq
  have hj_eq : j₂ = j₁ := Int.ofNat.inj (congrArg Prod.snd huniq)
  have hu₁_pos : 0 < u₁ := zero_lt_one.trans_le hu₁'.1
  have hmem₁ : u₁ ∈ sigmaFD F D d₁ := by
    rw [mem_sigmaFD_iff_mantissa hF hu₁_pos hd₁, mantissa_of_mem_Ico hF hu₁']
    exact hu₁
  have hmem₂ : u₁ ∈ sigmaFD F D d₂ := by
    rw [mem_sigmaFD_iff_mantissa hF hu₁_pos hd₂, mantissa_of_mem_Ico hF hu₁', ← hu_eq]
    exact hu₂
  have hd_eq : d₁ = d₂ := by
    by_contra hd_ne
    exact Set.disjoint_left.mp (pairwiseDisjoint_sigmaFD F D hd₁ hd₂ hd_ne) hmem₁ hmem₂
  exact hne (Prod.ext hd_eq hj_eq.symm)

/-- Unique logarithmic decomposition $w = F^L c$ with $L \in \mathbb{Z}$ and $c \in [1, F)$ for
$F > 1$ and $w > 0$, realized explicitly by $L = \lfloor \log_F w \rfloor$ and
$c = \mathrm{mantissa}_F(w)$. -/
theorem existsUnique_zpow_mul_Ico_of_pos {F w : ℝ} (hF : 1 < F) (hw : 0 < w) :
    ∃! p : ℤ × ℝ, p.2 ∈ Set.Ico 1 F ∧ w = F ^ p.1 * p.2 := by
  refine ⟨(⌊logb F w⌋, mantissa F w),
    ⟨mantissa_mem_Ico hF w, by rw [mul_comm, mantissa_mul_zpow_floor_logb hF hw]⟩, ?_⟩
  rintro ⟨L, c⟩ ⟨hc, hwc⟩
  have hu := (existsUnique_mantissa_mul_zpow hF hw).unique
    (y₁ := (c, L)) (y₂ := (mantissa F w, ⌊logb F w⌋))
    ⟨hc, by rw [mul_comm]; exact hwc⟩
    ⟨mantissa_mem_Ico hF w, (mantissa_mul_zpow_floor_logb hF hw).symm⟩
  exact Prod.ext (congrArg Prod.snd hu) (congrArg Prod.fst hu)

/-- Kossovsky's shifted partition of $(0, \infty)$ above $w = F^L c$ with $c \in [1, F)$ and
$L \in \mathbb{Z}$. -/
theorem kossovskyShiftedPartition_eq_Ioi {F c : ℝ} {D : ℕ} {L : ℤ} (hF : 1 < F) (hD : 1 ≤ D)
    (hc : c ∈ Set.Ico 1 F) :
    Set.Ioo 0 (F ^ L * c) ∪
      (⋃ d ∈ Icc 1 D, ⋃ j ∈ Set.Ici L, (fun u : ℝ ↦ u * F ^ j * c) '' mantissaBin F D d) =
      Set.Ioi 0 := by
  have hF0 : 0 < F := zero_lt_one.trans hF
  have hw : 0 < F ^ L * c := mul_pos (zpow_pos hF0 L) (zero_lt_one.trans_le hc.1)
  have hunion :
      (⋃ d ∈ Icc 1 D, ⋃ j ∈ Set.Ici L, (fun u : ℝ ↦ u * F ^ j * c) '' mantissaBin F D d) =
        ⋃ d ∈ Icc 1 D, ⋃ k : ℕ, (fun u : ℝ ↦ u * (F ^ L * c) * F ^ k) '' mantissaBin F D d := by
    refine Set.iUnion₂_congr fun d _ ↦ ?_
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_image]
    constructor
    · rintro ⟨j, hj, u, hu, rfl⟩
      refine ⟨(j - L).toNat, u, hu, ?_⟩
      have hadd : L + ((j - L).toNat : ℤ) = j := by omega
      calc u * (F ^ L * c) * F ^ (j - L).toNat
          = u * (F ^ L * F ^ ((j - L).toNat : ℤ)) * c := by rw [zpow_natCast]; ring
        _ = u * F ^ (L + ((j - L).toNat : ℤ)) * c := by rw [← zpow_add₀ hF0.ne']
        _ = u * F ^ j * c := by rw [hadd]
    · rintro ⟨k, u, hu, rfl⟩
      refine ⟨L + (k : ℤ), by omega, u, hu, ?_⟩
      calc u * F ^ (L + (k : ℤ)) * c
          = u * (F ^ L * F ^ (k : ℤ)) * c := by rw [zpow_add₀ hF0.ne']
        _ = u * (F ^ L * c) * F ^ k := by rw [zpow_natCast]; ring
  rw [hunion]
  exact kossovskyTruncatedPartition_eq_Ioi hF hD hw

/-- Kossovsky's scaled partition $\bigcup_{d=1}^D c \Sigma_{F,D}(d) = (0, \infty)$ ($c > 0$). -/
theorem kossovskyScaledPartition_eq_Ioi {F c : ℝ} {D : ℕ} (hF : 1 < F) (hD : 1 ≤ D) (hc : 0 < c) :
    (⋃ d ∈ Icc 1 D, (fun u : ℝ ↦ c * u) '' sigmaFD F D d) = Set.Ioi 0 := by
  ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Ioi]
  refine ⟨?_, fun hx ↦ ⟨rankFD F D (x / c), rankFD_mem_Icc hF hD (div_pos hx hc), x / c,
    mem_sigmaFD_rankFD hF hD (div_pos hx hc), mul_div_cancel₀ x hc.ne'⟩⟩
  rintro ⟨d, hd, u, hu, rfl⟩; have hd' := mem_Icc.mp hd
  simp only [sigmaFD_def, hd'.1, hd'.2, and_self, ↓reduceIte, Set.mem_iUnion, Set.mem_image] at hu
  rcases hu with ⟨j, v, hv, rfl⟩
  have : 1 ≤ v := (mantissaBin_subset_Ico hF hd hv).1
  have : 0 < F := zero_lt_one.trans hF; positivity

/-- Scale-equivariance: $x \in c \Sigma_{F,D}(d) \leftrightarrow R_{F,D}(x/c) = d$. -/
theorem mem_const_mul_sigmaFD_iff_rankFD_div {F c x : ℝ} {D d : ℕ} (hF : 1 < F) (hD : 1 ≤ D)
    (hc : 0 < c) (hx : 0 < x) :
    x ∈ (fun u : ℝ ↦ c * u) '' sigmaFD F D d ↔ rankFD F D (x / c) = d := by
  rw [rankFD_eq_iff_mem_sigmaFD hF hD (div_pos hx hc)]
  exact ⟨fun ⟨u, hu, hxu⟩ ↦ by rwa [← hxu, mul_div_cancel_left₀ u hc.ne'],
    fun h ↦ ⟨x / c, h, mul_div_cancel₀ x hc.ne'⟩⟩

/-- Base-$(D + 1)$ scaled first-digit characterization: for $F = D + 1$, $c > 0$, $x > 0$, and
$d \in \{1, \dots, D\}$, $x \in c \Sigma_{D+1,D}(d)$ iff the base-$(D + 1)$ first digit of $x / c$
equals $d$. -/
theorem mem_const_mul_sigmaFD_add_one_iff {D d : ℕ} {c x : ℝ} (hD : 1 ≤ D) (hc : 0 < c)
    (hx : 0 < x) (hd : d ∈ Icc 1 D) :
    x ∈ (fun u : ℝ ↦ c * u) '' sigmaFD ((D : ℝ) + 1) D d ↔
      ⌊mantissa ((D : ℝ) + 1) (x / c)⌋.toNat = d := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hF : 1 < (D : ℝ) + 1 := by linarith
  have hmem : x ∈ (fun u : ℝ ↦ c * u) '' sigmaFD ((D : ℝ) + 1) D d ↔
      x / c ∈ sigmaFD ((D : ℝ) + 1) D d :=
    ⟨fun ⟨u, hu, hxu⟩ ↦ by rwa [← hxu, mul_div_cancel_left₀ u hc.ne'],
      fun h ↦ ⟨x / c, h, mul_div_cancel₀ x hc.ne'⟩⟩
  rw [hmem, mem_sigmaFD_iff_mantissa hF (div_pos hx hc) hd, mantissaBin_def, Set.mem_Ico]
  have hlo : 1 + ((d : ℝ) - 1) * ((D : ℝ) + 1 - 1) / (D : ℝ) = (d : ℝ) := by
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hDpos.ne']; ring
  have hhi : 1 + (d : ℝ) * ((D : ℝ) + 1 - 1) / (D : ℝ) = (d : ℝ) + 1 := by
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hDpos.ne']; ring
  rw [hlo, hhi]
  have hm1 : 1 ≤ mantissa ((D : ℝ) + 1) (x / c) := one_le_mantissa hF.le _
  have hfl_pos : 0 ≤ ⌊mantissa ((D : ℝ) + 1) (x / c)⌋ :=
    Int.floor_nonneg.mpr (zero_le_one.trans hm1)
  constructor
  · rintro ⟨h1, h2⟩
    have hfl : ⌊mantissa ((D : ℝ) + 1) (x / c)⌋ = (d : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    omega
  · intro h
    have hfl : ⌊mantissa ((D : ℝ) + 1) (x / c)⌋ = (d : ℤ) := by omega
    have hbounds := Int.floor_eq_iff.mp hfl
    exact ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩

/-! ### Appendix 1: Reciprocal-Density Measure and George Andrews' Limit Theorem -/

/-- Reciprocal-density measure on $[w, L]$ with density $(\ln(L / w))^{-1} / x$. -/
noncomputable def reciprocalMeasure (w L : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc w L)).withDensity (fun x ↦ ENNReal.ofReal ((log (L / w))⁻¹ / x))

theorem reciprocalMeasure_def (w L : ℝ) : reciprocalMeasure w L =
    (volume.restrict (Set.Icc w L)).withDensity (fun x ↦ ENNReal.ofReal ((log (L / w))⁻¹ / x)) := by
  rfl

private lemma withDensity_inv_Ico {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (c / x))) (Set.Ico a b) =
      ENNReal.ofReal (c * log (b / a)) := by
  rw [withDensity_apply _ measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hcont : ContinuousOn (fun x : ℝ ↦ c / x) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id fun _ hx ↦ (ha.trans_le hx.1).ne'
  have hint : ∫ x in Set.Ioc a b, c / x = c * log (b / a) := by
    rw [← intervalIntegral.integral_of_le hab]; simp only [div_eq_mul_inv (c : ℝ)]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)]
  rw [← hint, ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self) (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦ div_nonneg hc
    (ha.trans hx.1).le)]

/-- For $0 < w < L$, `reciprocalMeasure w L` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_reciprocalMeasure {w L : ℝ} (hw : 0 < w) (hwL : w < L) :
    IsProbabilityMeasure (reciprocalMeasure w L) := by
  constructor
  have hLw : 0 < log (L / w) := log_pos ((one_lt_div hw).mpr hwL)
  rw [reciprocalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_congr_set Ico_ae_eq_Icc.symm, ← withDensity_apply _ measurableSet_Ico,
    withDensity_inv_Ico (inv_pos.mpr hLw).le hw hwL.le, inv_mul_cancel₀ hLw.ne',
    ENNReal.ofReal_one]

/-- Probability $\mathrm{Prob}(R_{F,D}(X_{w,L}) = d)$ under `reciprocalMeasure w L`. -/
noncomputable def reciprocalRankProb (F : ℝ) (D : ℕ) (w L : ℝ) (d : ℕ) : ℝ :=
  (reciprocalMeasure w L).real (sigmaFD F D d)

theorem reciprocalRankProb_def (F : ℝ) (D : ℕ) (w L : ℝ) (d : ℕ) : reciprocalRankProb F D w L d =
    (reciprocalMeasure w L).real (sigmaFD F D d) := by rfl

private lemma image_mantissaBin {F : ℝ} {D d : ℕ} (hF : 1 < F) (hd : 1 ≤ d) (j : ℤ) :
    (fun u : ℝ ↦ u * F ^ j) '' mantissaBin F D d =
      Set.Ico (kpNode F D (d - 1) * F ^ j) (kpNode F D d * F ^ j) := by
  have hFz : 0 < F ^ j := zpow_pos (zero_lt_one.trans hF) j
  rw [mantissaBin_eq_kpNode hd]; ext x; simp only [Set.mem_image, Set.mem_Ico]
  exact ⟨fun ⟨u, ⟨hu1, hu2⟩, hxu⟩ ↦ hxu ▸
      ⟨mul_le_mul_of_nonneg_right hu1 hFz.le, mul_lt_mul_of_pos_right hu2 hFz⟩,
    fun ⟨hx1, hx2⟩ ↦ ⟨x / F ^ j, ⟨(le_div_iff₀ hFz).mpr hx1, (div_lt_iff₀ hFz).mpr hx2⟩,
      div_mul_cancel₀ x hFz.ne'⟩⟩

/-- George Andrews' limit $\lim_{L \to \infty} \mathrm{Prob}(R_{F,D}(X_{w,L}) = d) = L_{F,D}(d)$. -/
theorem tendsto_reciprocalRankProb_atTop {F w : ℝ} {D d : ℕ} (hF : 1 < F) (hw : 0 < w)
    (hd : d ∈ Icc 1 D) :
    Tendsto (fun L : ℝ ↦ reciprocalRankProb F D w L d) atTop (nhds (glorqProb F D d)) := by
  have hd1 := (mem_Icc.mp hd).1; have hdD := (mem_Icc.mp hd).2; have hD := hd1.trans hdD
  have hF0 : 0 < F := zero_lt_one.trans hF; set a := kpNode F D (d - 1); set b := kpNode F D d
  have ha1 := one_le_kpNode hF.le D (d - 1); have hbF := kpNode_le_base hF hD hdD
  have hab : a < b := kpNode_strictMono hF hD (by omega : d - 1 < d)
  set k₀ : ℤ := ⌈logb F w⌉; let k₁ : ℝ → ℤ := fun L ↦ ⌊logb F L⌋
  let lo (L : ℝ) := ((k₁ L - k₀ : ℤ) : ℝ) * (log (L / w))⁻¹ * log (b / a)
  let hi (L : ℝ) := ((k₁ L + 1 - (k₀ - 1) : ℤ) : ℝ) * (log (L / w))⁻¹ * log (b / a)
  have hlim (C : ℝ) : Tendsto (fun L : ℝ ↦ (((k₁ L : ℝ) + C) * (log (L / w))⁻¹) * log (b / a))
      atTop (nhds (glorqProb F D d)) := by
    have hinv : Tendsto (fun L : ℝ ↦ (log (L / w))⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp
      (tendsto_log_atTop.comp (tendsto_id.atTop_div_const hw))
    have hdiff : Tendsto (fun L : ℝ ↦ ((k₁ L : ℝ) + C - logb F (L / w)) * (log (L / w))⁻¹)
        atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hinv.const_mul (|C + logb F w| + 1))
      filter_upwards [eventually_gt_atTop w] with L hL
      have hLw : 0 < log (L / w) := log_pos ((one_lt_div hw).mpr hL)
      rw [norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hLw)]
      refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr hLw).le
      rw [logb_div (hw.trans hL).ne' hw.ne', abs_le]
      exact ⟨by linarith [(Int.sub_one_lt_floor (logb F L)).le, neg_le_abs (C + logb F w)],
        by linarith [Int.floor_le (logb F L), le_abs_self (C + logb F w)]⟩
    have hconst : Tendsto (fun L : ℝ ↦ logb F (L / w) * (log (L / w))⁻¹) atTop (nhds (log F)⁻¹) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop w] with L hL
        have hLw : log (L / w) ≠ 0 := (log_pos ((one_lt_div hw).mpr hL)).ne'
        rw [logb, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hLw, one_mul])
    have hmain : Tendsto (fun L : ℝ ↦ ((k₁ L : ℝ) + C) * (log (L / w))⁻¹) atTop (nhds (log F)⁻¹) :=
      by simpa [sub_mul] using hdiff.add hconst
    have hprob : glorqProb F D d = (log F)⁻¹ * log (b / a) := by
      rw [glorqProb_eq_logb_kpNode_div hd1, logb, div_eq_inv_mul]
    simpa [hprob] using hmain.mul_const (log (b / a))
  have hlo_lim : Tendsto lo atTop (nhds (glorqProb F D d)) := by
    simpa [lo, Int.cast_sub, sub_eq_add_neg] using hlim (-(k₀ : ℝ))
  have hhi_lim : Tendsto hi atTop (nhds (glorqProb F D d)) :=
    (hlim (2 - (k₀ : ℝ))).congr fun L ↦ by dsimp [hi]; push_cast; ring
  have hmeas_sigma : MeasurableSet (sigmaFD F D d) := by
    simp only [sigmaFD_def, hd1, hdD, and_self, ↓reduceIte]
    exact MeasurableSet.iUnion fun j ↦ by rw [image_mantissaBin hF hd1 j]; exact measurableSet_Ico
  have hstep (i j : ℤ) (hij : i < j) : b * F ^ i ≤ a * F ^ j := ((mul_le_mul_of_nonneg_right hbF
    (zpow_pos hF0 i).le).trans_eq (by rw [mul_comm, ← zpow_add_one₀ hF0.ne'])).trans
    ((zpow_le_zpow_right₀ hF.le hij).trans (le_mul_of_one_le_left (zpow_pos hF0 j).le ha1))
  have hpow_le {x : ℝ} {k : ℤ} (hx : 0 < x) (hk : logb F x ≤ k) : x ≤ F ^ k := by
    rw [← rpow_logb hF0 hF.ne' hx, ← rpow_intCast]; exact rpow_le_rpow_of_exponent_le hF.le hk
  have hle_pow {x : ℝ} {k : ℤ} (hx : 0 < x) (hk : (k : ℝ) ≤ logb F x) : F ^ k ≤ x := by
    rw [← rpow_logb hF0 hF.ne' hx, ← rpow_intCast]; exact rpow_le_rpow_of_exponent_le hF.le hk
  have hpow_lt {x : ℝ} (k : ℤ) (hx : 0 < x) (hk : (k : ℝ) < logb F x) : F ^ k < x := by
    rw [← rpow_logb hF0 hF.ne' hx, ← rpow_intCast]; exact rpow_lt_rpow_of_exponent_lt hF hk
  have hlt_pow {x : ℝ} (k : ℤ) (hx : 0 < x) (hk : logb F x < k) : x < F ^ k := by
    rw [← rpow_logb hF0 hF.ne' hx, ← rpow_intCast]; exact rpow_lt_rpow_of_exponent_lt hF hk
  have hbounds : ∀ᶠ L in atTop,
      lo L ≤ reciprocalRankProb F D w L d ∧ reciprocalRankProb F D w L d ≤ hi L := by
    filter_upwards [eventually_gt_atTop (max w (F ^ k₀))] with L hL
    have hwL : w < L := (max_lt_iff.mp hL).1; have hFkL : F ^ k₀ < L := (max_lt_iff.mp hL).2
    have hk₀₁ : k₀ ≤ k₁ L := Int.le_floor.mpr ((le_logb_iff_rpow_le hF (hw.trans hwL)).mpr
      (by rw [rpow_intCast]; exact hFkL.le))
    have hLw : 0 < log (L / w) := log_pos ((one_lt_div hw).mpr hwL)
    let μ := volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((log (L / w))⁻¹ / x))
    let I (j : ℤ) := Set.Ico (a * F ^ j) (b * F ^ j)
    have hrec_eq : reciprocalMeasure w L (sigmaFD F D d) = μ (sigmaFD F D d ∩ Set.Icc w L) := by
      rw [reciprocalMeasure_def, withDensity_apply _ hmeas_sigma, Measure.restrict_restrict
        hmeas_sigma, ← withDensity_apply _ (hmeas_sigma.inter measurableSet_Icc)]
    have hI_meas (j : ℤ) : μ (I j) = ENNReal.ofReal ((log (L / w))⁻¹ * log (b / a)) := by
      have hFz : 0 < F ^ j := zpow_pos hF0 j
      dsimp [μ, I]; rw [withDensity_inv_Ico (inv_pos.mpr hLw).le (mul_pos
        (zero_lt_one.trans_le ha1) hFz) (mul_le_mul_of_nonneg_right hab.le hFz.le),
        mul_div_mul_right _ _ hFz.ne']
    have hsub : (⋃ j ∈ Finset.Ico k₀ (k₁ L), I j) ⊆ sigmaFD F D d ∩ Set.Icc w L := by
      rintro x hx; rw [Set.mem_iUnion₂] at hx; rcases hx with ⟨j, hj, hxI⟩
      rw [Finset.mem_Ico] at hj
      refine ⟨by simp only [sigmaFD_def, hd1, hdD, and_self, ↓reduceIte, Set.mem_iUnion]; exact ⟨j,
        by rwa [image_mantissaBin hF hd1 j]⟩, ?_⟩; have hFz : 0 < F ^ j := zpow_pos hF0 j
      have hw_le : w ≤ a * F ^ j := (hpow_le hw (Int.le_ceil _)).trans ((zpow_le_zpow_right₀ hF.le
        hj.1).trans (le_mul_of_one_le_left hFz.le ha1))
      have hL_ge : b * F ^ j ≤ L := ((mul_le_mul_of_nonneg_right hbF hFz.le).trans_eq (by rw
        [mul_comm, ← zpow_add_one₀ hF0.ne'])).trans ((zpow_le_zpow_right₀ hF.le hj.2).trans (hle_pow
        (hw.trans hwL) (Int.floor_le _))); exact ⟨hw_le.trans hxI.1, hxI.2.le.trans hL_ge⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico k₀ (k₁ L)) : Set ℤ) I := by
      intro i _ j _ hij; rw [Function.onFun, Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hstep i j hlt, hxi.2, hxj.1]
      · linarith [hstep j i hgt, hxj.2, hxi.1]
    have hsum_lo : μ (⋃ j ∈ Finset.Ico k₀ (k₁ L), I j) = ENNReal.ofReal (lo L) := by
      rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)]; simp_rw [hI_meas]
      rw [sum_const, Int.card_Ico, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, show (((k₁ L - k₀).toNat :
        ℕ) : ℝ) = (k₁ L - k₀ : ℤ) by exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hk₀₁)]
      dsimp [lo]; ring_nf
    have hfin : μ (sigmaFD F D d ∩ Set.Icc w L) ≠ ⊤ := by
      have hle : μ (sigmaFD F D d ∩ Set.Icc w L) ≤ μ (Set.Ico w (L + 1)) :=
        measure_mono fun x hx ↦ ⟨hx.2.1, hx.2.2.trans_lt (lt_add_one L)⟩
      refine ne_of_lt (lt_of_le_of_lt hle ?_)
      rw [withDensity_inv_Ico (inv_pos.mpr hLw).le hw (by linarith)]; exact ENNReal.ofReal_lt_top
    have hsup : sigmaFD F D d ∩ Set.Icc w L ⊆ ⋃ j ∈ Finset.Ico (k₀ - 1) (k₁ L + 1), I j := by
      rintro x ⟨hxS, hxw, hxL⟩
      simp only [sigmaFD_def, hd1, hdD, and_self, ↓reduceIte, Set.mem_iUnion] at hxS
      rcases hxS with ⟨j, hxj⟩; rw [image_mantissaBin hF hd1 j] at hxj
      rw [Set.mem_iUnion₂]; refine ⟨j, Finset.mem_Ico.mpr ⟨?_, ?_⟩, hxj⟩
      · have h1 : F ^ (k₀ - 1) < x := lt_of_lt_of_le
          (hpow_lt (k₀ - 1) hw (by push_cast; linarith [Int.ceil_lt_add_one (logb F w)])) hxw
        have h2 : x < F ^ (j + 1) := lt_of_lt_of_le hxj.2 ((mul_le_mul_of_nonneg_right hbF (zpow_pos
          hF0 j).le).trans_eq (by rw [mul_comm, ← zpow_add_one₀ hF0.ne']))
        have : k₀ - 1 < j + 1 := (zpow_lt_zpow_iff_right₀ hF).mp (h1.trans h2); omega
      · have h1 : F ^ j ≤ L :=
          (le_mul_of_one_le_left (zpow_pos hF0 j).le ha1).trans (hxj.1.trans hxL)
        have h2 : L < F ^ (k₁ L + 1) :=
          hlt_pow (k₁ L + 1) (hw.trans hwL) (by push_cast; exact Int.lt_floor_add_one _)
        exact (zpow_lt_zpow_iff_right₀ hF).mp (lt_of_le_of_lt h1 h2)
    have hle_lo := measure_mono (μ := μ) hsub; rw [hsum_lo, ← hrec_eq] at hle_lo
    have hle_hi : reciprocalMeasure w L (sigmaFD F D d) ≤ ENNReal.ofReal (hi L) := by
      rw [hrec_eq]; refine (measure_mono hsup).trans ((measure_biUnion_finset_le _ _).trans ?_)
      simp_rw [hI_meas]
      rw [sum_const, Int.card_Ico, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, show (((k₁ L + 1 - (k₀ -
        1)).toNat : ℕ) : ℝ) = (k₁ L + 1 - (k₀ - 1) : ℤ) by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k₁ L + 1 - (k₀ - 1))]
      dsimp [hi]; ring_nf; exact le_rfl
    have hhi_nonneg : 0 ≤ hi L := mul_nonneg (mul_nonneg (by exact_mod_cast (by omega : 0 ≤ k₁ L + 1
      - (k₀ - 1))) (inv_pos.mpr hLw).le) (log_pos ((one_lt_div (zero_lt_one.trans_le ha1)).mpr
      hab)).le; rw [reciprocalRankProb_def, Measure.real]
    refine ⟨(ENNReal.ofReal_le_iff_le_toReal (hrec_eq.symm ▸ hfin)).mp hle_lo,
      ENNReal.toReal_le_of_le_ofReal hhi_nonneg hle_hi⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim (hbounds.mono fun _ h ↦ h.1)
    (hbounds.mono fun _ h ↦ h.2)

end Papers.arxiv_2308_07773
